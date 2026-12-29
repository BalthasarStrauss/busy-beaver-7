(* SBC7_201.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 201) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_201_00 : ~halts (TM_from_str "1RB---_0LC0RE_1LD1RC_1RG0LE_0RF0LC_1LG1RA_1RG1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_201_01 : ~halts (TM_from_str "1RB---_0LC0RE_1LD1RD_0RE1LF_1RC0LD_0LD1LG_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_1RD1LD_0LE1RF_1LC0RD_0RD1RG_0RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_201_02 : ~halts (TM_from_str "1RB---_0LC0RE_1LE0RD_0LB1RA_1RF1LB_1RG0RF_1RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_201_03 : ~halts (TM_from_str "1RB---_0LC0RE_1LE1LD_1RD1RE_0RF0LG_1RG0RA_1RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_201_04 : ~halts (TM_from_str "1RB---_0LC0RE_1LF0RD_1RE0LC_1RC0RE_0LA0LG_1LB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_201_05 : ~halts (TM_from_str "1RB---_0LC0RE_1RD0LD_0RE1RB_1LB1RF_0RG1RA_1LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_201_06 : ~halts (TM_from_str "1RB---_0LC0RE_1RD1LB_0LD1RE_0RF0LA_1LB1RG_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_201_07 : ~halts (TM_from_str "1RB---_0LC0RE_1RD1LB_0LD1RE_0RF0LA_1LB1RG_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=010111 d1=010101 d1a=- *)
Lemma sbc7_201_08 : ~halts (TM_from_str "1RB---_0LC0RE_1RE0LD_1LC0LF_1RG1RA_0RA1RF_1LC0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;1;0;1;1;1] [0;1;0;1;0;1] [0;1;0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_201_09 : ~halts (TM_from_str "1RB---_0LC0RE_1RE0LD_1LE1LE_1RF0LB_1LC0RG_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_1LE0RD_1RE1RE_1LF0RB_1RC0LG_1LF1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_201_10 : ~halts (TM_from_str "1RB---_0LC0RE_1RE0LD_1RE0LE_0RF1LC_1LD1RG_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_201_11 : ~halts (TM_from_str "1RB---_0LC0RE_1RE1LD_0LB0RE_0RF0LA_0RG0RB_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_201_12 : ~halts (TM_from_str "1RB---_0LC0RE_1RE1LD_0LB0RE_0RF0LA_0RG1RE_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_201_13 : ~halts (TM_from_str "1RB---_0LC0RE_1RE1LD_0LC0RE_0RF0LA_1LB1RG_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_201_14 : ~halts (TM_from_str "1RB---_0LC0RE_1RE1LD_0LC0RE_0RF0LA_1LD1RG_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
