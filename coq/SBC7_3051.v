(* SBC7_3051.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3051) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3051_00 : ~halts (TM_from_str "1RB0LD_1RC1RF_0RD1LG_1LE1RB_0LB0RA_1LE---_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3051_01 : ~halts (TM_from_str "1RB0LD_1RC1RF_0RD1LG_1LE1RB_0LB0RA_1LE---_0RG0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3051_02 : ~halts (TM_from_str "1RB0LD_1RC1RF_0RD1LG_1LE1RB_0LB0RA_1LE0RC_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_3051_03 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA---_0LE0RD_0RA0RG_1RD0LG_1LD1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3051_04 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA---_1LA1LE_0RA0RF_1RG0LB_1RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_3051_05 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA---_1LA1LE_0RA1RF_1LF0RG_1RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_3051_06 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0LB_1RG1LE_0RE0LC_0RD---_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_3051_07 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0LD_0LC1LE_1RB0RG_1RE---_0RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_3051_08 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0LD_1LG1LE_0LC0RB_1RG---_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_3051_09 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0LG_0RA0LE_1LF---_1LG0LA_1RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0RG_0LA0RE_1RF---_1RG0RA_1LF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3051_10 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RA_1LA0LE_0RB1RE_0RG0RA_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3051_11 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RA_1LA0LE_0RB1RE_1RC0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3051_12 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RA_1LA0LE_0RB1RE_1RC1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3051_13 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RA_1LA0LE_0RB1RE_1RG0RA_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3051_14 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RA_1LA0LE_0RF1RE_1RC0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
