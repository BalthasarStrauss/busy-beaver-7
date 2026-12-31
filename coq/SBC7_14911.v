(* SBC7_14911.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14911) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14911_00 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RG1LD_1RE1RB_0RA0LF_---0LD_1LB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14911_01 : ~halts (TM_from_str "1RB0RE_1LC0RD_---0LD_1RA1LE_0LF1LG_0RA1RG_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14911_02 : ~halts (TM_from_str "1RB0RE_1LC0RD_---0LD_1RA1LE_1LF0LB_0RG1RA_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14911_03 : ~halts (TM_from_str "1RB0RE_1LC0RD_---0LD_1RA1LE_1LF0LB_0RG1RA_1RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14911_04 : ~halts (TM_from_str "1RB0RE_1LC0RD_---0LD_1RA1LE_1LF0LG_1RE1RA_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14911_05 : ~halts (TM_from_str "1RB0RE_1LC0RD_0LG1LD_1RA0LB_0RB0RF_0LB---_1LA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14911_06 : ~halts (TM_from_str "1RB0RE_1LC0RD_0LG1LD_1RA0LB_0RB1RF_1LB---_1LA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14911_07 : ~halts (TM_from_str "1RB0RE_1LC0RD_0RA0LD_1RE0LG_0LE1RF_1RB---_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_14911_08 : ~halts (TM_from_str "1RB0RE_1LC0RD_0RF0LD_1RA0LE_1LC0LG_1LF1RB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_14911_09 : ~halts (TM_from_str "1RB0RE_1LC0RD_0RF0LD_1RA0LE_1LC0RG_1LF1RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_14911_10 : ~halts (TM_from_str "1RB0RE_1LC0RD_0RF0LD_1RA0LE_1LC0RG_1LF1RB_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_14911_11 : ~halts (TM_from_str "1RB0RE_1LC0RD_0RF0LD_1RA0LE_1LC0RG_1LG1RB_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14911_12 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA0LC_1LC1RG_---1LF_0LD0RA_0LF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LD_1RA0RC_1RC1LG_---1RF_0RD0LA_0RF1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14911_13 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA0LC_1LC1RG_1RB1LF_0LD---_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LD_1RA0RC_1RC1LG_1LB1RF_0RD---_0RA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14911_14 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA0LC_1RA0LB_0RF0LA_1RD0RG_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
