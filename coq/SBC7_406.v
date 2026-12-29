(* SBC7_406.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 406) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_406_00 : ~halts (TM_from_str "1RB---_0RC0LA_1LC1RD_0RG0LE_1RB1LF_0LE1LG_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_406_01 : ~halts (TM_from_str "1RB---_0RC0LA_1RD1LE_0RE0LB_1LF0RG_0LC0LG_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RA_1LD1RE_0LE0RB_1RF0LG_0RC0RG_0RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_406_02 : ~halts (TM_from_str "1RB---_0RC0LB_0RD0RB_1RE1RA_0LF0LG_1RB1LG_0LE1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_406_03 : ~halts (TM_from_str "1RB---_0RC0LB_0RD0RB_1RE1RA_0LF0LG_1RB1LG_0LE1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_406_04 : ~halts (TM_from_str "1RB---_0RC0LB_0RD0RB_1RE1RA_0LF0RG_1RB1LG_0LE1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_406_05 : ~halts (TM_from_str "1RB---_0RC0LB_0RD0RB_1RE1RA_0LF0RG_1RB1LG_0LE1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_406_06 : ~halts (TM_from_str "1RB---_0RC0LB_0RD0RB_1RE1RF_0LF0LG_1RB1LG_0LE1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_406_07 : ~halts (TM_from_str "1RB---_0RC0LB_0RD0RB_1RE1RF_0LF0RG_1RB1LG_0LE1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_406_08 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RF_0LE1RB_0RG0LF_1RE1LD_0LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_406_09 : ~halts (TM_from_str "1RB---_0RC0LB_1RD0RB_0RE0RA_0LF1LA_1LG1LD_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_406_10 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RF_1LE0LB_1RC0LB_0RF0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_406_11 : ~halts (TM_from_str "1RB---_0RC0LC_1RD0LE_1RE1RA_1LF1RA_0LC0LG_1RC1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_406_12 : ~halts (TM_from_str "1RB---_0RC0LC_1RD0RG_0LE0RF_1RG1LF_0LD1RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010000 d1=110000 d1a=1 *)
Lemma sbc7_406_13 : ~halts (TM_from_str "1RB---_0RC0LC_1RD0RG_1LE0LG_1RC0LF_0LD1LC_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;0;0] [1;1;0;0;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_406_14 : ~halts (TM_from_str "1RB---_0RC0LC_1RD1RG_1LE0LB_1RC0LF_0LD0LG_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.
