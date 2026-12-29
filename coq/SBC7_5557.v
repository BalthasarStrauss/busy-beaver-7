(* SBC7_5557.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5557) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=111001 d1=101001 d1a=- *)
Lemma sbc7_5557_00 : ~halts (TM_from_str "1RB0RD_0RC0LF_1LD0RA_0RE1LA_0LA1LF_0LD1LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RF_1RD0LA_0LE1RA_0RA1RF_0RD1RG_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;0;1] [1;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5557_01 : ~halts (TM_from_str "1RB0RD_0RC0LF_1LD1RA_0LE---_1LF0RD_0LA0RG_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5557_02 : ~halts (TM_from_str "1RB0RD_0RC0LF_1LD1RA_0LE---_1LF0RD_0LA0RG_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5557_03 : ~halts (TM_from_str "1RB0RD_0RC0LF_1LD1RA_0LE---_1LF1LF_0LA0RG_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5557_04 : ~halts (TM_from_str "1RB0RD_0RC0LF_1LD1RA_0LE---_1LF1RE_0LA0RG_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5557_05 : ~halts (TM_from_str "1RB0RD_0RC0LF_1LD1RA_0LE---_1LF1RF_0LA0RG_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5557_06 : ~halts (TM_from_str "1RB0RD_0RC0LF_1LD1RA_0LE---_1RB0LB_0LA0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5557_07 : ~halts (TM_from_str "1RB0RD_0RC0LF_1LD1RA_0LE---_1RB0LB_0LG0RG_0RB1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5557_08 : ~halts (TM_from_str "1RB0RD_0RC0LF_1LD1RA_0LE---_1RB0LB_0RC0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5557_09 : ~halts (TM_from_str "1RB0RD_0RC0LF_1LD1RA_0LE---_1RB0LB_0RC0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5557_10 : ~halts (TM_from_str "1RB0RD_0RC0LF_1LD1RA_0LE---_1RB1LF_0LE0RG_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5557_11 : ~halts (TM_from_str "1RB0RD_0RC0LF_1LD1RA_0LE---_1RD1LF_0LA0RG_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5557_12 : ~halts (TM_from_str "1RB0RD_0RC0LF_1LD1RA_0LE---_1RF0LB_0LG0RG_0RB1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5557_13 : ~halts (TM_from_str "1RB0RD_0RC0LF_1LD1RA_0LE---_1RF0LB_0RC0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5557_14 : ~halts (TM_from_str "1RB0RD_0RC0LF_1LD1RA_0LE---_1RF0LB_0RC0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
