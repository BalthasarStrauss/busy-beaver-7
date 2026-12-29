(* SBC7_6123.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6123) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0100 d1a=- *)
Lemma sbc7_6123_00 : ~halts (TM_from_str "1RB0RF_0LC0RC_1RE1LD_1LB0RF_0RA0LG_---1RE_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LC_1LE1RD_1RB0LF_0LA0RG_---1LE_0RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0100 d1a=- *)
Lemma sbc7_6123_01 : ~halts (TM_from_str "1RB0RF_0LC0RC_1RE1LD_1LB1LE_0RA0LG_---1RE_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LC_1LE1RD_1RB1RE_0LA0RG_---1LE_0RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0100 d1a=- *)
Lemma sbc7_6123_02 : ~halts (TM_from_str "1RB0RF_0LC0RC_1RE1LD_1LB1LE_0RA0LG_0LB1RE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LC_1LE1RD_1RB1RE_0LA0RG_0RB1LE_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1000 d1a=- *)
Lemma sbc7_6123_03 : ~halts (TM_from_str "1RB0RF_0LC0RC_1RE1LD_1LB1LE_0RA0LG_1LA1RE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LC_1LE1RD_1RB1RE_0LA0RG_1RA1LE_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_6123_04 : ~halts (TM_from_str "1RB0RF_0LC0RC_1RE1LD_1LB1LE_0RA1LG_0LC1RE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LC_1LE1RD_1RB1RE_0LA1RG_0RC1LE_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_6123_05 : ~halts (TM_from_str "1RB0RF_0LC0RD_---1LD_0LE1RA_1RF1LG_1LD1RA_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_6123_06 : ~halts (TM_from_str "1RB0RF_0LC0RD_0LA1RD_0RE0LC_1LF1RA_0LG---_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_6123_07 : ~halts (TM_from_str "1RB0RF_0LC0RD_0LD1LA_1LE1RG_1LA0LA_---1LC_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LD_0RD1RA_1RE1LG_1RA0RA_---1RC_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_6123_08 : ~halts (TM_from_str "1RB0RF_0LC0RD_0LD1LA_1LE1RG_1LA0LE_---1LC_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LD_0RD1RA_1RE1LG_1RA0RE_---1RC_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6123_09 : ~halts (TM_from_str "1RB0RF_0LC0RD_0LD1RD_1LE1LE_1RA0LC_0RA0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6123_10 : ~halts (TM_from_str "1RB0RF_0LC0RD_0LD1RD_1LE1LE_1RA0LC_0RA0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6123_11 : ~halts (TM_from_str "1RB0RF_0LC0RD_0LD1RD_1LE1LE_1RA0LC_0RA0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6123_12 : ~halts (TM_from_str "1RB0RF_0LC0RD_0LD1RD_1LE1LE_1RA0LC_0RA0RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_6123_13 : ~halts (TM_from_str "1RB0RF_0LC0RD_0LD1RD_1LE1RG_1LA0LE_---1LC_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LD_0RD1LD_1RE1LG_1RA0RE_---1RC_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_6123_14 : ~halts (TM_from_str "1RB0RF_0LC0RD_0LG0RD_1RE0LC_0LA0RA_1LC---_1LD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LD_0RG0LD_1LE0RC_0RA0LA_1RC---_1RD1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
