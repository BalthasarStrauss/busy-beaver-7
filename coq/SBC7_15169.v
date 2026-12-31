(* SBC7_15169.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15169) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15169_00 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RE0LD_1LB0RC_0RA0RD_0LC1LE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_1LE0RD_1RB0LC_0LA0LD_0RC1RE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15169_01 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RE0LD_1LB0RC_0RA0RD_0LC1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_1LE0RD_1RB0LC_0LA0LD_0RC1RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15169_02 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RE0LD_1LB1LE_0RA0LB_0LC0RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_1LE0RD_1RB1RE_0LA0RB_0RC0LF_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat A B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15169_03 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RE0LD_1LB1LF_0RA0LF_0LC0RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_1LE0RD_1RB1RF_0LA0RF_0RC0LF_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15169_04 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RE0LD_1RE0LE_1RB0LA_1RC0RF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_15169_05 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RE0RD_1LB1RE_1LF0RA_1RG0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_1LE0LD_1RB1LE_1RF0LA_1LG0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D B [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15169_06 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RE1LD_0LB0LC_0LE1LF_0RF1RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_1LE1RD_0RB0RC_0RE1RF_0LF1LA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_15169_07 : ~halts (TM_from_str "1RB0RG_1LC0LG_---0LD_0LE1RA_1RF1LB_1RD1RA_1LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_15169_08 : ~halts (TM_from_str "1RB0RG_1LC0LG_---0LD_1RE1LB_1RF1RA_1RB1RA_0LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E A [0] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15169_09 : ~halts (TM_from_str "1RB0RG_1LC0LG_0LE0RD_1RA0LC_1RF0RB_0LF1LD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RG_0RE0LD_1LA0RC_1LF0LB_0RF1RD_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15169_10 : ~halts (TM_from_str "1RB0RG_1LC0LG_0LE1LD_1LC0LC_1LF1RG_0RE---_1LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RG_0RE1RD_1RC0RC_1RF1LG_0LE---_1RA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15169_11 : ~halts (TM_from_str "1RB0RG_1LC0LG_1LE1LD_1LC0LC_1LF0RG_0RA---_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RG_1RE1RD_1RC0RC_1RF0LG_0LA---_0RA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15169_12 : ~halts (TM_from_str "1RB0RG_1LC0LG_1LE1LD_1LC0LC_1LF0RG_0RA---_1LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RG_1RE1RD_1RC0RC_1RF0LG_0LA---_1RA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15169_13 : ~halts (TM_from_str "1RB0RG_1LC0LG_1LE1LD_1LC0LC_1LF0RG_0RE---_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RG_1RE1RD_1RC0RC_1RF0LG_0LE---_0RA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15169_14 : ~halts (TM_from_str "1RB0RG_1LC0LG_1LE1LD_1LC0LC_1LF0RG_0RE---_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RG_1RE1RD_1RC0RC_1RF0LG_0LE---_0RG1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
