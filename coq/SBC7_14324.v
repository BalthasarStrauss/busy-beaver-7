(* SBC7_14324.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14324) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14324_00 : ~halts (TM_from_str "1RB0LG_0LC1LA_0RF0LD_0LE1LC_1RC1LB_1LD0RD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RA_0LF0RD_0RE1RC_1LC1RB_1RD0LD_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14324_01 : ~halts (TM_from_str "1RB0LG_0LC1LA_1LD0RB_1RE0LF_---0RF_1LC1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RA_1RD0LB_1LE0RF_---0LF_1RC1LG_1LB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G G F [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14324_02 : ~halts (TM_from_str "1RB0LG_0LC1LA_1RE1LD_0LE0RF_0RF0LB_1LB0RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RA_1LE1RD_0RE0LF_0LF0RB_1RB0LB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14324_03 : ~halts (TM_from_str "1RB0LG_0LC1LA_1RF1LD_1LE0RE_0LC1RF_0RD0RB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RA_1LF1RD_1RE0LE_0RC1LF_0LD0LB_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14324_04 : ~halts (TM_from_str "1RB0LG_0LC1LA_1RF1LD_1LE0RE_0LC1RF_0RD1RB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RA_1LF1RD_1RE0LE_0RC1LF_0LD1LB_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_14324_05 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RD1LA_0RE1LC_1LF0RF_1LC0RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RB_1LD1RA_0LE1RC_1RF0LF_1RC0LB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_14324_06 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RD1LA_0RE1LC_1LF0RF_1LC0RB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RB_1LD1RA_0LE1RC_1RF0LF_1RC0LB_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14324_07 : ~halts (TM_from_str "1RB0LG_0LC1LC_0LA0RD_1LE0RE_0LF0RE_1RA1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RC_0RA0LD_1RE0LE_0RF0LE_1LA1RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14324_08 : ~halts (TM_from_str "1RB0LG_0LC1LC_0LA0RD_1LE0RE_0LF0RG_1RA1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RC_0RA0LD_1RE0LE_0RF0LG_1LA1RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14324_09 : ~halts (TM_from_str "1RB0LG_0LC1LC_0LA0RD_1LE0RE_0LF1LA_1RA1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RC_0RA0LD_1RE0LE_0RF1RA_1LA1RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14324_10 : ~halts (TM_from_str "1RB0LG_0LC1LC_0RE0LD_1RC1LE_1LF0RF_0LD0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RC_0LE0RD_1LC1RE_1RF0LF_0RD0LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14324_11 : ~halts (TM_from_str "1RB0LG_0LC1LC_1RE1RD_0LE---_1LA0LF_0LG0RG_1RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RC_1LE1LD_0RE---_1RA0RF_0RG0LG_1LC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14324_12 : ~halts (TM_from_str "1RB0LG_0LC1LD_0LA0RD_1LE0RE_0LF0RE_1RA1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RD_0RA0LD_1RE0LE_0RF0LE_1LA1RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14324_13 : ~halts (TM_from_str "1RB0LG_0LC1LD_0LA0RD_1RE0LC_0LF1RB_1LA1RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RD_0RA0LD_1LE0RC_0RF1LB_1RA1LF_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14324_14 : ~halts (TM_from_str "1RB0LG_0LC1LD_0LA0RD_1RE0LC_1LE0LF_1LD1RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RD_0RA0LD_1LE0RC_1RE0RF_1RD1LA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
