(* SBC7_5699.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5699) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5699_00 : ~halts (TM_from_str "1RB0RD_1RC1LF_1RD0LD_0RE0LD_1LF1RG_0LC0RA_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5699_01 : ~halts (TM_from_str "1RB0RD_1RC1LF_1RD0LD_0RE1RF_1LF1RG_0LC0RA_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5699_02 : ~halts (TM_from_str "1RB0RD_1RC1LF_1RD0LD_0RE1RG_1LF1RA_0LC0RA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_5699_03 : ~halts (TM_from_str "1RB0RD_1RC1LF_1RD0RC_1LE0RB_0LB0LB_0RF0LG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5699_04 : ~halts (TM_from_str "1RB0RD_1RC1LF_1RD1LA_0RE1LE_1RF1RG_0LD0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_5699_05 : ~halts (TM_from_str "1RB0RD_1RC1LG_0LD1RB_1RD1LE_1LC1RF_0RG0RE_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_5699_06 : ~halts (TM_from_str "1RB0RD_1RC1LG_1LD---_0RE1RA_1LC1LF_0LB0LC_1LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RG_1RD---_0LE1LA_1RC1RF_0RB0RC_1RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_5699_07 : ~halts (TM_from_str "1RB0RD_1RC1LG_1LD---_0RE1RA_1LC1LF_0LB0RD_1LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RG_1RD---_0LE1LA_1RC1RF_0RB0LD_1RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_5699_08 : ~halts (TM_from_str "1RB0RD_1RC1LG_1LD0LG_1RG0LE_1LF1LF_0LC---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RG_1RD0RG_1LG0RE_1RF1RF_0RC---_1RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_5699_09 : ~halts (TM_from_str "1RB0RD_1RC1LG_1LD0RD_1RB1LE_0LG1RF_1LA0LF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RG_1RD0LD_1LB1RE_0RG1LF_1RA0RF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5699_10 : ~halts (TM_from_str "1RB0RD_1RC1LG_1RD0LD_0RE1RF_1LF1RA_0LC---_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5699_11 : ~halts (TM_from_str "1RB0RD_1RC1LG_1RD0LD_0RE1RF_1LF1RA_0LC---_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5699_12 : ~halts (TM_from_str "1RB0RD_1RC1LG_1RD0LD_0RE1RF_1LF1RG_0LC---_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_5699_13 : ~halts (TM_from_str "1RB0RD_1RC1RA_0RD0RG_1LE0LD_1LB0LF_---1LA_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_5699_14 : ~halts (TM_from_str "1RB0RD_1RC1RA_0RD0RG_1LE0LD_1LB0LF_---1LA_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.
