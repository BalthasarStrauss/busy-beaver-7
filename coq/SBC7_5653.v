(* SBC7_5653.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5653) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_5653_00 : ~halts (TM_from_str "1RB0RD_1LC1RD_1LA0LB_0RE0RA_0RF0LB_1LG1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_5653_01 : ~halts (TM_from_str "1RB0RD_1LC1RD_1LA0LB_0RE0RA_0RF0LF_1LC1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_5653_02 : ~halts (TM_from_str "1RB0RD_1LC1RD_1LA0LB_0RF0RE_1RB---_0RG0LG_1LC1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5653_03 : ~halts (TM_from_str "1RB0RD_1LC1RD_1LA1RC_1RE0LE_1LF1RG_---0LC_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5653_04 : ~halts (TM_from_str "1RB0RD_1LC1RD_1LA1RC_1RE0LE_1LF1RG_---0LC_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5653_05 : ~halts (TM_from_str "1RB0RD_1LC1RD_1LA1RC_1RE0LE_1LF1RG_---0LC_1LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5653_06 : ~halts (TM_from_str "1RB0RD_1LC1RD_1LA1RC_1RG0LE_1LF---_0RA0LC_1LF1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_5653_07 : ~halts (TM_from_str "1RB0RD_1LC1RD_1RA0LD_1RE0LF_1RB0RG_1LD1LC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5653_08 : ~halts (TM_from_str "1RB0RD_1LC1RD_1RE0LD_0RE0RB_0LB0RF_1RA0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5653_09 : ~halts (TM_from_str "1RB0RD_1LC1RD_1RE0LD_0RE0RB_0LB0RF_1RA1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_5653_10 : ~halts (TM_from_str "1RB0RD_1LC1RE_---0LD_1RA0LF_0LE1RD_1LD1LG_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LE_---0RD_1LA0RF_0RE1LD_1RD1RG_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;1;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_5653_11 : ~halts (TM_from_str "1RB0RD_1LC1RE_---0LD_1RA0LF_1RA1RD_1LD1LG_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LE_---0RD_1LA0RF_1LA1LD_1RD1RG_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;1;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_5653_12 : ~halts (TM_from_str "1RB0RD_1LC1RE_---0LD_1RA0LF_1RA1RE_1LD1LG_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LE_---0RD_1LA0RF_1LA1LE_1RD1RG_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;1;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_5653_13 : ~halts (TM_from_str "1RB0RD_1LC1RE_---0LD_1RA0LF_1RA1RG_1LD1LG_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LE_---0RD_1LA0RF_1LA1LG_1RD1RG_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;1;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_5653_14 : ~halts (TM_from_str "1RB0RD_1LC1RE_---0LD_1RA0LG_0LE1RF_1RA0LC_1LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LE_---0RD_1LA0RG_0RE1LF_1LA0RC_1RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;1;1;1] [0;0;1] [0;0;1] 15000%N. Qed.
