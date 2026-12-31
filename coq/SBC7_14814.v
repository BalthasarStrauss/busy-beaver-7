(* SBC7_14814.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14814) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14814_00 : ~halts (TM_from_str "1RB0RE_0LC0RF_1RF1RD_0LE---_0RF1LB_0RG0LA_1LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14814_01 : ~halts (TM_from_str "1RB0RE_0LC0RG_0LD1LC_1RD1RA_1RC0RF_1LD1RA_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14814_02 : ~halts (TM_from_str "1RB0RE_0LC0RG_0LD1LC_1RD1RA_1RF0RF_1RA1RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14814_03 : ~halts (TM_from_str "1RB0RE_0LC0RG_0LD1LC_1RD1RA_1RF0RF_1RC1RA_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14814_04 : ~halts (TM_from_str "1RB0RE_0LC0RG_0LD1LC_1RE1RA_1RF0RD_1RA1RA_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14814_05 : ~halts (TM_from_str "1RB0RE_0LC0RG_0LD1LC_1RE1RA_1RF0RD_1RC1RA_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_14814_06 : ~halts (TM_from_str "1RB0RE_0LC0RG_0RD1RC_1LE1RA_0LF---_1LC0LG_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14814_07 : ~halts (TM_from_str "1RB0RE_0LC0RG_0RD1RC_1LE1RA_0LF---_1RB0LG_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14814_08 : ~halts (TM_from_str "1RB0RE_0LC0RG_1LD1LC_1RA0LA_1RA1RF_1RB1LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LG_1RD1RC_1LA0RA_1LA1LF_1LB1RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A C [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14814_09 : ~halts (TM_from_str "1RB0RE_0LC0RG_1LF1LD_0RE1RA_0RB0LC_1RB1LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14814_10 : ~halts (TM_from_str "1RB0RE_0LC0RG_1LF1LD_0RE1RA_0RB0LE_1RB1LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_14814_11 : ~halts (TM_from_str "1RB0RE_0LC0RG_1LG1RD_0LA1LB_0RF---_1RG1LC_0LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14814_12 : ~halts (TM_from_str "1RB0RE_0LC0RG_1RD1LD_0RA0LB_1LF---_0LB0RA_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14814_13 : ~halts (TM_from_str "1RB0RE_0LC0RG_1RD1LD_0RA0LB_1LF---_0LB0RA_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14814_14 : ~halts (TM_from_str "1RB0RE_0LC0RG_1RD1LD_0RA0LB_1LF---_0LB0RA_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
