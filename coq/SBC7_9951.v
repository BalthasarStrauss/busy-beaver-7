(* SBC7_9951.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9951) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9951_00 : ~halts (TM_from_str "1RB1LF_1LC0LD_1RE0LD_1LC1RE_0RB0RA_1LG0RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9951_01 : ~halts (TM_from_str "1RB1LF_1LC0LD_1RE0LD_1LE0RB_0RD0RA_0LG---_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RD_1LE0RD_1RE0LB_0LD0LA_0RG---_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_9951_02 : ~halts (TM_from_str "1RB1LF_1LC0LD_1RE1RB_0LG1LB_1RA1RE_0RE0RF_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_9951_03 : ~halts (TM_from_str "1RB1LF_1LC0LD_1RE1RB_1LG1LB_1RA1RE_0RE0RF_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9951_04 : ~halts (TM_from_str "1RB1LF_1LC0LE_---0LD_1RA1LF_0LG0RD_1LG1RB_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RE_---0RD_1LA1RF_0RG0LD_1RG1LB_0RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9951_05 : ~halts (TM_from_str "1RB1LF_1LC0LE_---0LD_1RA1RE_0LG0RF_1RA0LB_1RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RE_---0RD_1LA1LE_0RG0LF_1LA0RB_1LD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9951_06 : ~halts (TM_from_str "1RB1LF_1LC0LE_---0LD_1RA1RE_0LG0RF_1RA0LB_1RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RE_---0RD_1LA1LE_0RG0LF_1LA0RB_1LF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9951_07 : ~halts (TM_from_str "1RB1LF_1LC0LE_0LA1RD_0RE0LC_1LC0RC_0LD1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RE_0RA1LD_0LE0RC_1RC0LC_0RD1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9951_08 : ~halts (TM_from_str "1RB1LF_1LC0LE_0LF0LD_1RA1LE_0LD1RC_---0RG_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_9951_09 : ~halts (TM_from_str "1RB1LF_1LC0LE_0RF0LD_1LA0LG_1RC0RE_1RB0LE_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_9951_10 : ~halts (TM_from_str "1RB1LF_1LC0LE_0RF0LD_1LA1LG_1RC0RE_1RB0LE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=110111 d1a=11011 *)
Lemma sbc7_9951_11 : ~halts (TM_from_str "1RB1LF_1LC0LE_1LF1LD_1LE0LB_0LB1RG_1RA0RE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RE_1RF1RD_1RE0RB_0RB1LG_1LA0LE_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;0;1;1;1] [0;0;1;0;0;1] [1;1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_9951_12 : ~halts (TM_from_str "1RB1LF_1LC0LE_1RD1LD_0RB0RA_1LA0RD_0LG---_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RE_1LD1RD_0LB0LA_1RA0LD_0RG---_1RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A G D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9951_13 : ~halts (TM_from_str "1RB1LF_1LC0LE_1RF1LD_1LE0RE_0LC1RG_0RD---_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RE_1LF1RD_1RE0LE_0RC1LG_0LD---_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9951_14 : ~halts (TM_from_str "1RB1LF_1LC0LF_---0RD_1RA1LE_0LD0RB_1RE0RG_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
