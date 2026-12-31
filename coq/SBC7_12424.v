(* SBC7_12424.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12424) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_12424_00 : ~halts (TM_from_str "1RB1RG_1LC1RD_---0LD_0LE0RG_1LF1RE_1RA1LC_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_12424_01 : ~halts (TM_from_str "1RB1RG_1LC1RD_---0LD_0RE1LE_0LF0RA_1RA1LC_0LG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12424_02 : ~halts (TM_from_str "1RB1RG_1LC1RD_0LB0LD_0LE0RF_1RF1LD_0RA0LB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_12424_03 : ~halts (TM_from_str "1RB1RG_1LC1RD_0LD1RB_1LE0RA_1LF0LF_0RB0LE_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LD_0RD1LB_1RE0LA_1RF0RF_0LB0RE_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A E F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12424_04 : ~halts (TM_from_str "1RB1RG_1LC1RD_0LE0LD_0LE0RF_1RF1LD_0RA0LB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_12424_05 : ~halts (TM_from_str "1RB1RG_1LC1RD_0LF0LD_1RA0LE_0RC1LC_1LD0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;0;0] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_12424_06 : ~halts (TM_from_str "1RB1RG_1LC1RD_0LF0RB_0RE0RC_0RB1RA_1LA1LC_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=- *)
Lemma sbc7_12424_07 : ~halts (TM_from_str "1RB1RG_1LC1RD_0LF0RD_0RA0LE_0LC0RF_1RG1LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LD_0RF0LD_0LA0RE_0RC0LF_1LG1RB_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12424_08 : ~halts (TM_from_str "1RB1RG_1LC1RD_0LF1LA_0RA1LE_---0LF_1RA1LB_1RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_12424_09 : ~halts (TM_from_str "1RB1RG_1LC1RD_0RA0LD_0LE---_1LF0RC_0LC0LB_0LG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LD_0LA0RD_0RE---_1RF0LC_0RC0RB_0RG0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_12424_10 : ~halts (TM_from_str "1RB1RG_1LC1RD_0RA0LD_0LE0LF_1LF0RC_0LC0LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LD_0LA0RD_0RE0RF_1RF0LC_0RC0RB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12424_11 : ~halts (TM_from_str "1RB1RG_1LC1RD_0RB0LD_0LE0RF_1RF1LD_0RA0LB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12424_12 : ~halts (TM_from_str "1RB1RG_1LC1RD_0RE0LD_0LE0RF_1RF1LD_0RA0LB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_12424_13 : ~halts (TM_from_str "1RB1RG_1LC1RD_1LA0LB_0RG0LE_1LC0RF_0RA---_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_12424_14 : ~halts (TM_from_str "1RB1RG_1LC1RD_1LA0LD_0RE0LB_1RF---_1RG0LG_1LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.
