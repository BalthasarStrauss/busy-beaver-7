(* SBC7_15305.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15305) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15305_00 : ~halts (TM_from_str "1RB1LA_1LC0RD_0LF0RD_0RA1LE_0LC0RD_1LD0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LD_0RF0LD_0LA1RE_0RC0LD_1RD0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F C [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15305_01 : ~halts (TM_from_str "1RB1LA_1LC0RD_0LF0RD_0RA1LE_0LC1LA_1LD0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LD_0RF0LD_0LA1RE_0RC1RA_1RD0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F C [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15305_02 : ~halts (TM_from_str "1RB1LA_1LC0RD_0LF0RD_0RA1LE_0LC1LD_1LD0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LD_0RF0LD_0LA1RE_0RC1RD_1RD0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F C [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15305_03 : ~halts (TM_from_str "1RB1LA_1LC0RD_0LF0RD_0RA1LE_0LC1LF_1LD0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LD_0RF0LD_0LA1RE_0RC1RF_1RD0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F C [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15305_04 : ~halts (TM_from_str "1RB1LA_1LC0RD_0LF0RD_0RA1LE_0LC1LF_1LD0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LD_0RF0LD_0LA1RE_0RC1RF_1RD0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F C [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15305_05 : ~halts (TM_from_str "1RB1LA_1LC0RD_0LF0RD_0RA1LE_0LC1LG_1LD0LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LD_0RF0LD_0LA1RE_0RC1RG_1RD0RC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15305_06 : ~halts (TM_from_str "1RB1LA_1LC0RD_0LF0RD_0RA1LE_0LC1LG_1LD0LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LD_0RF0LD_0LA1RE_0RC1RG_1RD0RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15305_07 : ~halts (TM_from_str "1RB1LA_1LC0RD_0RE1LD_0LE0RA_0RB1LF_1LG---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LD_0LE1RD_0RE0LA_0LB1RF_1RG---_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15305_08 : ~halts (TM_from_str "1RB1LA_1LC0RD_0RE1LD_0LE0RA_0RB1LF_1LG---_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LD_0LE1RD_0RE0LA_0LB1RF_1RG---_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15305_09 : ~halts (TM_from_str "1RB1LA_1LC0RD_0RF1LD_1LE0RA_1LF0LG_0RA0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LD_0LF1RD_1RE0LA_1RF0RG_0LA0RD_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15305_10 : ~halts (TM_from_str "1RB1LA_1LC0RD_0RF1LD_1LE0RA_1LF0LG_1RB0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LD_0LF1RD_1RE0LA_1RF0RG_1LB0RD_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15305_11 : ~halts (TM_from_str "1RB1LA_1LC0RD_0RF1LD_1LE0RA_1LF0LG_1RC0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LD_0LF1RD_1RE0LA_1RF0RG_1LC0RD_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_15305_12 : ~halts (TM_from_str "1RB1LA_1LC0RD_1LD1LB_1RE1LG_---0RF_1LB0RA_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LD_1RD1RB_1LE1RG_---0LF_1RB0LA_0RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B C [0] [0] [0;1;0] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_15305_13 : ~halts (TM_from_str "1RB1LA_1LC0RD_1LD1LB_1RE1LG_---0RF_1LB0RA_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LD_1RD1RB_1LE1RG_---0LF_1RB0LA_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B C [0] [0] [0;1;0] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15305_14 : ~halts (TM_from_str "1RB1LA_1LC0RD_1LF1LD_0LE0LG_0RB0LE_0RA0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LD_1RF1RD_0RE0RG_0LB0RE_0LA0RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [0] [0;1] [0] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
