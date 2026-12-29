(* SBC7_5738.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5738) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5738_00 : ~halts (TM_from_str "1RB0RE_0LC0LG_1LD0LB_1RA0RB_1LF0RF_1LD0RC_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RG_1RD0RB_1LA0LB_1RF0LF_1RD0LC_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5738_01 : ~halts (TM_from_str "1RB0RE_0LC0LG_1LD0LB_1RA1RB_1LF0RF_1LD0RC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RG_1RD0RB_1LA1LB_1RF0LF_1RD0LC_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_5738_02 : ~halts (TM_from_str "1RB0RE_0LC0LG_1LE0LD_1LC0RF_1RD1LA_0RA0RE_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RG_1RE0RD_1RC0LF_1LD1RA_0LA0LE_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1001 d1a=1001 *)
Lemma sbc7_5738_03 : ~halts (TM_from_str "1RB0RE_0LC0LG_1RD1LB_0RA0LD_1RF---_1RC0RD_0LD0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;0;1] [1;0;1;0] [1;0;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_5738_04 : ~halts (TM_from_str "1RB0RE_0LC0LG_1RD1LB_0RA0LD_1RF---_1RC0RD_1LB0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_5738_05 : ~halts (TM_from_str "1RB0RE_0LC0LG_1RD1LB_0RA0LD_1RF---_1RC0RD_1RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5738_06 : ~halts (TM_from_str "1RB0RE_0LC0LG_1RE1LD_0LE0RA_0RF0LB_1LB0RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RG_1LE1RD_0RE0LA_0LF0RB_1RB0LB_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5738_07 : ~halts (TM_from_str "1RB0RE_0LC0LG_1RF1LD_1LE1RF_0LC0RB_0RD1LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RG_1LF1RD_1RE1LF_0RC0LB_0LD1RA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5738_08 : ~halts (TM_from_str "1RB0RE_0LC0RA_---1RD_1LE0LG_1RB0LF_1LD0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LA_---1LD_1RE0RG_1LB0RF_1RD0LA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5738_09 : ~halts (TM_from_str "1RB0RE_0LC0RA_---1RD_1LE0LG_1RB0LF_1LD0RE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LA_---1LD_1RE0RG_1LB0RF_1RD0LE_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5738_10 : ~halts (TM_from_str "1RB0RE_0LC0RA_0LA1RD_1LE0LG_1RB0LF_1LD1RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LA_0RA1LD_1RE0RG_1LB0RF_1RD1LC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5738_11 : ~halts (TM_from_str "1RB0RE_0LC0RA_0LB1RD_1LE0LG_1RB0LF_1LD1RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LA_0RB1LD_1RE0RG_1LB0RF_1RD1LC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_5738_12 : ~halts (TM_from_str "1RB0RE_0LC0RA_0LD0RB_1RE0LF_1RF---_0RG1LB_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5738_13 : ~halts (TM_from_str "1RB0RE_0LC0RA_0LE1RD_1LE---_1RB0LF_1LG1LD_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LA_0RE1LD_1RE---_1LB0RF_1RG1RD_0LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5738_14 : ~halts (TM_from_str "1RB0RE_0LC0RA_0LE1RD_1LE0LC_1RB0LF_1LD1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LA_0RE1LD_1RE0RC_1LB0RF_1RD1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.
