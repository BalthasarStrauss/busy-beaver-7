(* SBC7_2201.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2201) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2201_00 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LB0RC_0LE---_1RF1LE_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2201_01 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LB0RC_1RE---_1LF1RG_1RE1LF_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2201_02 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LB1LA_0LE---_1RF1LE_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2201_03 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LB1LA_1RE---_1LF1RG_1RE1LF_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001011 d1=111111 d1a=111 *)
Lemma sbc7_2201_04 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LB1LE_1RA0RG_---1LF_0LB0LC_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001011 d1=111111 d1a=111 *)
Lemma sbc7_2201_05 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LB1LE_1RA0RG_---1LF_1RA0LC_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001011 d1=111111 d1a=111 *)
Lemma sbc7_2201_06 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LB1LE_1RA0RG_---1LF_1RF0LC_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2201_07 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LB1LG_1RE1LD_1LD1RF_1RA0RE_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_2201_08 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LD---_1RE1LF_0RF0LB_0LG0RE_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_2201_09 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LD---_1RE1LF_0RF0LB_0LG0RE_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_2201_10 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LD---_1RE1LF_0RF0LB_0LG0RE_0RA1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_2201_11 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LD---_1RE1LF_0RF0LB_0LG0RE_0RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_2201_12 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LD---_1RE1RF_0RF0LB_0LG0RE_0RA1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=100111 d1a=1 *)
Lemma sbc7_2201_13 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LD0LE_0RE0RF_1LB0RC_0LG0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;1] [1;0;0;1;1;1] [1;1;0;1;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=100111 d1a=1 *)
Lemma sbc7_2201_14 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LD0LE_0RE0RF_1LB0RC_1LA0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;1] [1;0;0;1;1;1] [1;1;0;1;1;0] [1] [1;1;1] 15000%N. Qed.
