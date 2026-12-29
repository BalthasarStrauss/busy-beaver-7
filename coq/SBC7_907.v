(* SBC7_907.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 907) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_907_00 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RF_1LE1RD_1RG0LF_0RA1LG_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_907_01 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RF_1LE1RD_1RG0LF_0RA1RG_0LB1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_907_02 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RG_0LG0RE_0RF0LC_1LD1LA_1RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RC_0RD0LG_0RG0LE_0LF0RC_1RD1RA_1LE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_907_03 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RG_1LE1RD_1RF0LB_---1RG_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_907_04 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RG_1LE1RD_1RF0LB_---1RG_0RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_907_05 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RG_1LE1RD_1RF0LB_0LC1RG_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_907_06 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RG_1LE1RD_1RF0LB_0LG1RE_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_907_07 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RG_1LE1RD_1RF0LB_0LG1RE_1RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_907_08 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RG_1LE1RD_1RF0LB_0LG1RG_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_907_09 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RG_1LE1RD_1RF0LB_0LG1RG_1RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_907_10 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RG_1LE1RD_1RF0LB_0RA1RF_0RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_907_11 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RG_1LE1RD_1RF0LB_0RG1RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_907_12 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RG_1LE1RD_1RF0LB_0RG1RG_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_907_13 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RG_1LE1RD_1RF0LB_1LD1RG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_907_14 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RG_1LE1RD_1RF0LB_1RB1RG_0RA1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.
