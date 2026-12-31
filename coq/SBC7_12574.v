(* SBC7_12574.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12574) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12574_00 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LD0RD_0RF1LE_0LC1RF_1RA0LD_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12574_01 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LD0RD_0RF1LE_0LC1RF_1RA0LD_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_12574_02 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LD0RF_1RB0LE_1LF1LC_0RA0LC_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_12574_03 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LD1RF_0RA0LE_0LF0LD_1LD0RD_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_12574_04 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LD1RF_0RA0LE_0LF0LD_1LD0RD_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12574_05 : ~halts (TM_from_str "1RB1RG_1RC1RD_1RD---_0LE0RF_1RF1LD_0RA0LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12574_06 : ~halts (TM_from_str "1RB1RG_1RC1RD_1RD0LG_1LE0RA_1LC0RF_---0RD_1LC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_12574_07 : ~halts (TM_from_str "1RB1RG_1RC1RD_1RD1LF_1RE1RA_1LF0RC_1LD1LA_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_12574_08 : ~halts (TM_from_str "1RB1RG_1RC1RE_0LC1RD_1LE0RE_0RA0LF_0LD0LE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_12574_09 : ~halts (TM_from_str "1RB1RG_1RC1RE_0LC1RD_1LE0RE_0RA0LF_0LD0LE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12574_10 : ~halts (TM_from_str "1RB1RG_1RC1RE_0LD---_1LF0LE_0LD1LD_1RA1LF_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12574_11 : ~halts (TM_from_str "1RB1RG_1RC1RE_0LD---_1RF0LE_0LD1LD_1RA1LF_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12574_12 : ~halts (TM_from_str "1RB1RG_1RC1RE_0LD---_1RF1LE_0LD0RF_0RA0LB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12574_13 : ~halts (TM_from_str "1RB1RG_1RC1RE_0LD---_1RF1LE_0LD0RF_0RA0LB_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12574_14 : ~halts (TM_from_str "1RB1RG_1RC1RE_0LD---_1RF1LE_0LD1LC_0RA0RF_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
