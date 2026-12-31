(* SBC7_10598.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10598) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_10598_00 : ~halts (TM_from_str "1RB1RA_1RC1RE_0RD---_1LA1LG_1RF1RC_0RG0RA_1LG0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10598_01 : ~halts (TM_from_str "1RB1RA_1RC1RE_1LD1RF_1LE0LE_0LF0LD_1LA0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LE_1RD1LF_1RE0RE_0RF0RD_1RA0LG_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_10598_02 : ~halts (TM_from_str "1RB1RA_1RC1RE_1RD---_0LB1LG_0RF0LD_1LC1RA_1LF0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_10598_03 : ~halts (TM_from_str "1RB1RA_1RC1RE_1RD---_0LB1LG_0RF0RC_1LC1RA_1LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_10598_04 : ~halts (TM_from_str "1RB1RA_1RC1RE_1RD---_0LB1LG_0RF0RC_1LC1RA_1LF0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_10598_05 : ~halts (TM_from_str "1RB1RA_1RC1RE_1RD---_0LB1LG_0RF0RC_1LC1RA_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_10598_06 : ~halts (TM_from_str "1RB1RA_1RC1RE_1RD---_0LB1LG_0RF0RC_1LC1RA_1RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_10598_07 : ~halts (TM_from_str "1RB1RA_1RC1RE_1RD0RB_1LC1LA_1LF0LG_---0LE_0LD0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1111 *)
Lemma sbc7_10598_08 : ~halts (TM_from_str "1RB1RA_1RC1RE_1RD1LE_0LC---_0RA1RF_1LA0LG_0RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1111 *)
Lemma sbc7_10598_09 : ~halts (TM_from_str "1RB1RA_1RC1RE_1RD1LE_0LC---_0RA1RF_1LA0LG_1LE1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1111 *)
Lemma sbc7_10598_10 : ~halts (TM_from_str "1RB1RA_1RC1RE_1RD1LE_0LC---_0RA1RF_1LA0LG_1RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10598_11 : ~halts (TM_from_str "1RB1RA_1RC1RF_0LD1RA_1LB1LE_1LC0LD_0RC0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_10598_12 : ~halts (TM_from_str "1RB1RA_1RC1RF_0RD0LE_0LE---_1LF1LG_0RA1RC_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1111 *)
Lemma sbc7_10598_13 : ~halts (TM_from_str "1RB1RA_1RC1RF_0RD0LE_0LE---_1LF1LG_0RA1RG_1LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1111 *)
Lemma sbc7_10598_14 : ~halts (TM_from_str "1RB1RA_1RC1RF_0RD0RD_0LE---_1LF1LG_0RA1RG_1LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;1] 15000%N. Qed.
