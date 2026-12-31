(* SBC7_17229.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17229) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17229_00 : ~halts (TM_from_str "1RB1RF_1RC1RG_0LD0RA_0RG1RE_1LF0LC_1RC0LE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17229_01 : ~halts (TM_from_str "1RB1RF_1RC1RG_0LD0RE_1RA0LC_1LF0RB_0LC---_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17229_02 : ~halts (TM_from_str "1RB1RF_1RC1RG_0RD---_1LE0RA_0LF0LG_1RD0RE_1RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_17229_03 : ~halts (TM_from_str "1RB1RF_1RC1RG_0RD0LC_1LE0RB_0LF1LA_---1LE_0RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G D [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_17229_04 : ~halts (TM_from_str "1RB1RF_1RC1RG_0RD0LC_1RE0RB_0LF1LA_---1LE_0RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G D [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_17229_05 : ~halts (TM_from_str "1RB1RF_1RC1RG_0RD0LF_1LE0RB_0LF1LA_---1LE_0RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G D [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_17229_06 : ~halts (TM_from_str "1RB1RF_1RC1RG_0RD0LF_1RE0RB_0LF1LA_---1LE_0RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G D [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_17229_07 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD0RA_1LE0LE_1RA0LC_---0RE_0LD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [1] [0] [1] [0;1;1] [0;1;0] [0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_17229_08 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD0RE_0RA1LE_0LD0LC_0RB---_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17229_09 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD0RE_1LA1LC_1RA1RF_0RC0LD_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17229_10 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD1RE_1RA0LC_1LD0RB_1RC---_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17229_11 : ~halts (TM_from_str "1RB1RF_1RC1RG_1RD---_1LE0RG_1LA0RA_0RD0LF_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17229_12 : ~halts (TM_from_str "1RB1RG_0LB0LC_0RD1RE_1LA0RE_0RF---_1LD1RC_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17229_13 : ~halts (TM_from_str "1RB1RG_0LB0LC_0RD1RE_1LA0RG_0RF---_1LD1RC_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17229_14 : ~halts (TM_from_str "1RB1RG_0LB0RC_1LD1RE_1LA---_0RF0RD_1LA0RG_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
