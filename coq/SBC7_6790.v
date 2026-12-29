(* SBC7_6790.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6790) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_6790_00 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LD1RD_1RF1LE_0LF0LC_0RA0LF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_6790_01 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LD1RD_1RF1LE_0LF0LC_0RA0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_6790_02 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LF0LD_1RA0LE_0RB1LC_1RE1LC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_6790_03 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LF0LD_1RA0LE_0RB1LC_1RG1LC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1 *)
Lemma sbc7_6790_04 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LF0LD_1RA0LE_1RC1LC_1RG1LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_6790_05 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LF0RB_0RE0RC_0RB1RA_1LA1LC_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_6790_06 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LF0RB_0RE0RC_0RB1RA_1LA1LF_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_6790_07 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LF0RB_0RE1LA_0RB1RA_1LA1LC_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_6790_08 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LF0RD_1RG0LE_0RB1LC_0LD1LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_6790_09 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LF0RD_1RG0LE_0RB1LC_0LD1RF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6790_10 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LF1LA_0RA1RE_1RF---_1RG0LG_0RB0LG") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6790_11 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LF1LA_0RA1RE_1RF---_1RG0LG_0RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_6790_12 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LG1LA_1RE0LE_0RG0RF_1RD---_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_6790_13 : ~halts (TM_from_str "1RB0RG_1LC1RD_0RA0LD_0LE0LC_1LF0RC_1RB0LB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LD_0LA0RD_0RE0RC_1RF0LC_1LB0RB_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6790_14 : ~halts (TM_from_str "1RB0RG_1LC1RD_0RD0LC_0LE1LA_1LC0RF_1RA---_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
