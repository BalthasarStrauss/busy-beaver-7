(* SBC7_20219.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20219) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20219_00 : ~halts (TM_from_str "1RB1RE_0RC0RF_1LD1RA_0LE1LC_0LF0LD_1LB0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LF_1RD1LA_0RE1RC_0RF0RD_1RB0LG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20219_01 : ~halts (TM_from_str "1RB1RE_0RC0RF_1LD1RG_0LA0RB_0LB0RD_0LE---_1LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_20219_02 : ~halts (TM_from_str "1RB1RE_0RC0RF_1RD0LD_1LC0LA_1LA1LE_1RB1RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F B [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_20219_03 : ~halts (TM_from_str "1RB1RE_0RC0RF_1RD0LD_1LC1LA_1LA1LE_1RB1RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F B [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_20219_04 : ~halts (TM_from_str "1RB1RE_0RC0RF_1RD0LD_1LC1LE_1LA1LE_1RB1RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F B [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20219_05 : ~halts (TM_from_str "1RB1RE_0RC0RF_1RD0LE_0LA1RA_1LC1RD_1RB0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20219_06 : ~halts (TM_from_str "1RB1RE_0RC0RF_1RD0LE_0LA1RA_1LC1RE_1RB1RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20219_07 : ~halts (TM_from_str "1RB1RE_0RC0RF_1RD0LE_0LA1RF_1LC1RD_1RB1RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20219_08 : ~halts (TM_from_str "1RB1RE_0RC0RF_1RD0LG_0LE---_1LA0LF_0RG1RB_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20219_09 : ~halts (TM_from_str "1RB1RE_0RC0RG_0RD---_1LE0RA_1LF0LG_1RD0LE_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20219_10 : ~halts (TM_from_str "1RB1RE_0RC0RG_0RD---_1LE0RA_1LF1LE_1RD0LE_0LB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20219_11 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1LA_1LA1LE_---0LF_1RD0LC_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LG_1RD1RA_1RA1RE_---0RF_1LD0RC_1LB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20219_12 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1RA_0LA0RB_0LF---_1LG0LB_0LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20219_13 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1RA_0LA0RB_0LF0RD_1LE0LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20219_14 : ~halts (TM_from_str "1RB1RE_0RC0RG_1RD0RF_0LA1RB_1LF1RE_0LB0LE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F B [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
