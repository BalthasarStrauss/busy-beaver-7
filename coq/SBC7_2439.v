(* SBC7_2439.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2439) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_2439_00 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA0LD_1LA1RD_1RF---_1RG0LG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_2439_01 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA0LD_1LA1RG_1RF---_0RA0RA_1LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_2439_02 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA0LD_1LA1RG_1RF---_1LD0RA_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_2439_03 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA0LD_1LA1RG_1RF---_1LD1LD_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_2439_04 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA0LD_1LA1RG_1RF---_1LG0RA_0RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_2439_05 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA0LD_1LB1RD_1RG0RF_1RG---_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_2439_06 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA0LD_1RE1LF_0RF0LF_0RB0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LE_1RA0RD_1LE1RF_0LF0RF_0LB0RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;0;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_2439_07 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA0LD_1RE1LF_0RF0LF_0RB1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LE_1RA0RD_1LE1RF_0LF0RF_0LB1RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;0;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_2439_08 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RA0LC_1RF---_1RG0LG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2439_09 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RA0RA_1LF---_1RD0RG_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_2439_10 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RA0RE_1RF0LG_1RD0LD_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_2439_11 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RA0RE_1RF1LG_1RD0LD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2439_12 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RA0RF_0LF---_1RG0RG_1RD1LD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_2439_13 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RA0RG_0RF---_1RD0LD_1RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_2439_14 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RA0RG_1RF---_1RD0LD_1RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.
