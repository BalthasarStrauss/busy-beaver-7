(* SBC7_6142.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6142) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6142_00 : ~halts (TM_from_str "1RB0RF_0LC1LA_1RG1LD_0LE1LG_0RF0LB_1LB0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RA_1LG1RD_0RE1RG_0LF0RB_1RB0LB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_6142_01 : ~halts (TM_from_str "1RB0RF_0LC1LB_0RF1LD_0LE0LB_0RA0RG_1RF1RE_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_6142_02 : ~halts (TM_from_str "1RB0RF_0LC1LB_0RF1LD_0LE0LB_0RA0RG_1RF1RE_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6142_03 : ~halts (TM_from_str "1RB0RF_0LC1LB_1RD0RC_1RE1RG_1LB1RA_---0RE_1LB0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6142_04 : ~halts (TM_from_str "1RB0RF_0LC1LB_1RD1LB_0LE---_0RA1RF_0RG0RD_0LA1RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6142_05 : ~halts (TM_from_str "1RB0RF_0LC1LB_1RD1LB_0LE---_0RA1RF_0RG0RD_0LD1RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6142_06 : ~halts (TM_from_str "1RB0RF_0LC1LB_1RD1LB_0LE---_0RA1RF_0RG0RD_1LD1RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_6142_07 : ~halts (TM_from_str "1RB0RF_0LC1LB_1RE1LD_1LB1LE_0RA1LG_0LC1RE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RB_1LE1RD_1RB1RE_0LA1RG_0RC1LE_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6142_08 : ~halts (TM_from_str "1RB0RF_0LC1LB_1RE1RD_0LB0RE_1RF---_1RD1RG_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6142_09 : ~halts (TM_from_str "1RB0RF_0LC1LB_1RE1RD_1RC0LB_1RF0RA_0LD0RG_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6142_10 : ~halts (TM_from_str "1RB0RF_0LC1LB_1RE1RD_1RC0LB_1RF0RA_0LD1RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6142_11 : ~halts (TM_from_str "1RB0RF_0LC1LB_1RE1RD_1RE0RA_1RF1RG_1LE1RD_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6142_12 : ~halts (TM_from_str "1RB0RF_0LC1LB_1RF0RD_0LE1RG_1LB---_0RD0RE_0RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_6142_13 : ~halts (TM_from_str "1RB0RF_0LC1LC_0LE1RD_1LB1LA_1LA0LD_0RG1RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RC_0RE1LD_1RB1RA_1RA0RD_0LG1LA_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6142_14 : ~halts (TM_from_str "1RB0RF_0LC1LC_0RF0LD_0LE---_1RC1LB_1LD1RG_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RC_0LF0RD_0RE---_1LC1RB_1RD1LG_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
