(* SBC7_4473.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4473) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4473_00 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LD0LC_1RE1RA_0LD0RA_0RE1RE_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4473_01 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE0LD_0LC---_1RB1LG_0RA1RF_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RE0RD_0RC---_1LB1RG_0LA1LF_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4473_02 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE0LD_0LC0RA_1RB0LA_0RA0LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RE0RD_0RC0LA_1LB0RA_0LA0RA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4473_03 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE0LD_0LC0RA_1RB0LA_0RA0LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RE0RD_0RC0LA_1LB0RA_0LA0RA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4473_04 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE0LD_0LC0RA_1RB0LA_0RA0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RE0RD_0RC0LA_1LB0RA_0LA0RE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4473_05 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE0LD_0LC0RE_1RB0LA_0RA0LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RE0RD_0RC0LE_1LB0RA_0LA0RA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4473_06 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE0LD_0LC0RE_1RB0LA_0RA0LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RE0RD_0RC0LE_1LB0RA_0LA0RA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_4473_07 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE0LD_0LC0RE_1RB0LA_0RA0LE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RE0RD_0RC0LE_1LB0RA_0LA0RE_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_4473_08 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE0LD_0LE---_1LA1RG_0RA0RF_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RE0RD_0RE---_1RA1LG_0LA0LF_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_4473_09 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE0LD_1LB0LG_1RF---_0RA1RA_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RE0RD_1RB0RG_1LF---_0LA1LA_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_4473_10 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE0LD_1LB1LF_1RF---_0RA1RA_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RE0RD_1RB1RF_1LF---_0LA1LA_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4473_11 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE0RD_0LF0RC_0LD0RA_1RA1LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RE0LD_0RF0LC_0RD0LA_1LA1RB_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4473_12 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE0RD_0RB0RB_1LA0LB_1RD1RC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_4473_13 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE1LD_0LC1LA_1RC1RB_1LE0RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RE1RD_0RC1RA_1LC1LB_1RE0LE_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_4473_14 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LG0LD_1LE---_0RF0LG_0RA0LB_1RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.
