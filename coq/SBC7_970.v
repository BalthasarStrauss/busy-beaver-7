(* SBC7_970.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 970) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_970_00 : ~halts (TM_from_str "1RB---_1RC0RD_0LD1RG_1RC1RE_1LF1RC_0LG0LE_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_970_01 : ~halts (TM_from_str "1RB---_1RC0RD_0RD0LA_0LE1RG_1LF0RC_0LB0LG_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_970_02 : ~halts (TM_from_str "1RB---_1RC0RD_0RD1LD_1LE1RB_1LC1LF_1LG1LB_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_0LD1RD_1RE1LB_1RC1RF_1RG1RB_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_970_03 : ~halts (TM_from_str "1RB---_1RC0RD_1LB0LE_0LG1LE_0LF0RA_1LC1LD_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_1RB0RE_0RG1RE_0RF0LA_1RC1RD_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_970_04 : ~halts (TM_from_str "1RB---_1RC0RD_1LB0LE_0LG1LE_0LF0RA_1LG1LD_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_1RB0RE_0RG1RE_0RF0LA_1RG1RD_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_970_05 : ~halts (TM_from_str "1RB---_1RC0RD_1LB0LE_1LF0RE_0LD0RA_1LG1RB_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_970_06 : ~halts (TM_from_str "1RB---_1RC0RD_1LB0RA_0LB1RE_1LF0LC_0LG0LE_1LA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;1;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_970_07 : ~halts (TM_from_str "1RB---_1RC0RD_1LB0RA_0LB1RE_1LF0LC_1LG0LE_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;1;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_970_08 : ~halts (TM_from_str "1RB---_1RC0RD_1LB0RA_0LB1RE_1LF0LC_1LG0LE_1LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;1;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_970_09 : ~halts (TM_from_str "1RB---_1RC0RD_1LB0RA_0LB1RE_1LF0LC_1LG0LE_1RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_970_10 : ~halts (TM_from_str "1RB---_1RC0RD_1LB0RA_0LG1RE_1LF0LC_1LG0LE_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;1;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_970_11 : ~halts (TM_from_str "1RB---_1RC0RD_1LB0RA_1LF1RE_1LF0LC_0LG0LE_1LA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;1;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_970_12 : ~halts (TM_from_str "1RB---_1RC0RD_1LB0RA_1LF1RE_1LF0LC_1LG0LE_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;1;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_970_13 : ~halts (TM_from_str "1RB---_1RC0RD_1LB0RA_1LF1RE_1LF0LC_1LG0LE_1LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;1;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_970_14 : ~halts (TM_from_str "1RB---_1RC0RD_1LB0RA_1LF1RE_1LF0LC_1LG0LE_1RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.
