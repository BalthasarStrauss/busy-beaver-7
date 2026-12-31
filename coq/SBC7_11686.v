(* SBC7_11686.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11686) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11686_00 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD1RG_0LA0RB_1LD0LC_0RE---_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11686_01 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD1RG_0LA0RB_1LD0LC_0RE---_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11686_02 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD1RG_0LA0RB_1LD0LE_0RE---_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11686_03 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD1RG_0LA0RB_1LD1RA_0RG---_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_11686_04 : ~halts (TM_from_str "1RB1RE_0RC1LF_1RD---_1LE0LB_1RF0LB_1LD0RG_0LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_11686_05 : ~halts (TM_from_str "1RB1RE_0RC1LF_1RD---_1LE0LB_1RF0LB_1LD0RG_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_11686_06 : ~halts (TM_from_str "1RB1RE_0RC1LF_1RD---_1LE0LB_1RF0LB_1LD0RG_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_11686_07 : ~halts (TM_from_str "1RB1RE_0RC1LF_1RD---_1LE0LB_1RF0LB_1LD0RG_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_11686_08 : ~halts (TM_from_str "1RB1RE_0RC1LF_1RD---_1LE0LB_1RF0LB_1LD0RG_1RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=101101 d1a=1011 *)
Lemma sbc7_11686_09 : ~halts (TM_from_str "1RB1RE_0RC1LF_1RD0LB_1LA1RB_---1LB_0LB1LG_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RF_1LD0RB_1RA1LB_---1RB_0RB1RG_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;1;0;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11686_10 : ~halts (TM_from_str "1RB1RE_0RC1LG_0LD---_0LE0LG_1RF1LD_0RA0RF_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_11686_11 : ~halts (TM_from_str "1RB1RE_0RC1LG_0LD---_0LE0LG_1RF1LD_0RA0RG_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11686_12 : ~halts (TM_from_str "1RB1RE_0RC1LG_0LD1RA_0RE0LE_1LF---_0LA0RB_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11686_13 : ~halts (TM_from_str "1RB1RE_0RC1LG_0LD1RA_0RE0LE_1LF---_0LA0RD_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11686_14 : ~halts (TM_from_str "1RB1RE_0RC1LG_0LD1RA_0RE0LE_1LF0RB_0LA0RD_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
