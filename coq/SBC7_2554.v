(* SBC7_2554.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2554) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_2554_00 : ~halts (TM_from_str "1RB0LD_0LC1RG_0RD0RB_1LE0RG_0LF0RB_1LA---_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_2554_01 : ~halts (TM_from_str "1RB0LD_0LC1RG_0RD0RB_1LE0RG_0LF0RB_1LA---_0RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_2554_02 : ~halts (TM_from_str "1RB0LD_0LC1RG_0RD0RD_1LE0RG_0LF0RB_1LA---_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_2554_03 : ~halts (TM_from_str "1RB0LD_0LC1RG_0RD1RC_1LE0RA_0LF0LC_0RA1LF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_2554_04 : ~halts (TM_from_str "1RB0LD_0LC1RG_0RD1RC_1LE0RA_0LF0RD_0RA1LF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2554_05 : ~halts (TM_from_str "1RB0LD_0LC1RG_0RE0LD_1RC1LF_1RA0RC_1LB---_1RE1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_2554_06 : ~halts (TM_from_str "1RB0LD_0LC1RG_0RE0RD_1LE0RG_0LF0RB_1LA---_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2554_07 : ~halts (TM_from_str "1RB0LD_0LC1RG_0RE1RD_0RB0LC_1LF---_0LA0RD_0RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2554_08 : ~halts (TM_from_str "1RB0LD_0LC1RG_0RE1RD_0RB0LD_1LF---_0LA0RD_0RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2554_09 : ~halts (TM_from_str "1RB0LD_0LC1RG_0RE1RD_0RB1LF_1LF---_0LA0RD_0RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_2554_10 : ~halts (TM_from_str "1RB0LD_0LC1RG_0RG0RD_1LE0RB_0LF0RB_1LA---_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_2554_11 : ~halts (TM_from_str "1RB0LD_0LC1RG_0RG0RD_1LE0RB_0LF0RB_1LA---_0RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_2554_12 : ~halts (TM_from_str "1RB0LD_0LC1RG_1LA0RD_1LE0RG_0LF0RB_1LA---_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_2554_13 : ~halts (TM_from_str "1RB0LD_0LC1RG_1LE0RD_0LC---_1LF0RB_1LA1LD_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1LG_1RE0LD_0RC---_1RF0LB_1RA1RD_0LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110 d1=010 d1a=- *)
Lemma sbc7_2554_14 : ~halts (TM_from_str "1RB0LD_0LC1RG_1LG0RD_0LE0LC_1LF---_1LA1LD_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1LG_1RG0LD_0RE0RC_1RF---_1RA1RD_1LA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.
