(* SBC7_17279.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17279) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17279_00 : ~halts (TM_from_str "1RB1RG_0RC0RD_0RD---_0LD1LE_1LF0LD_1RA0RD_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17279_01 : ~halts (TM_from_str "1RB1RG_0RC0RD_0RD---_1LE1RF_1LA0RC_0RE0LG_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17279_02 : ~halts (TM_from_str "1RB1RG_0RC0RD_0RD---_1LE1RF_1LA0RC_0RE1LA_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17279_03 : ~halts (TM_from_str "1RB1RG_0RC0RD_0RD---_1LE1RF_1LA0RC_0RE1RE_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=110010 d1=100010 d1a=- *)
Lemma sbc7_17279_04 : ~halts (TM_from_str "1RB1RG_0RC0RE_0LD0LF_1LB1LA_0RA1LC_1LE---_1LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LE_0RD0RF_1RB1RA_0LA1RC_1RE---_1RG0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D B [0] [0] [0;1;0] [0] [1;1;0;0;1;0] [1;0;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17279_05 : ~halts (TM_from_str "1RB1RG_0RC0RE_0RD---_1LE0RF_1LA1LF_0RA0LC_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat G G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17279_06 : ~halts (TM_from_str "1RB1RG_0RC0RE_0RD---_1LE0RF_1LA1LF_0RA0LG_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat G G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17279_07 : ~halts (TM_from_str "1RB1RG_0RC0RE_0RD---_1LE0RF_1LA1LF_0RA1LE_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat G G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17279_08 : ~halts (TM_from_str "1RB1RG_0RC0RE_0RD---_1LE0RF_1LA1LF_0RA1RD_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17279_09 : ~halts (TM_from_str "1RB1RG_0RC0RE_0RD---_1LE0RF_1LA1LF_0RA1RE_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17279_10 : ~halts (TM_from_str "1RB1RG_0RC0RE_0RD0LC_1LE1RA_0LF0RB_0LA1RD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17279_11 : ~halts (TM_from_str "1RB1RG_0RC0RE_0RD0RB_1LE1RA_0LF---_0LA1LG_0LF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17279_12 : ~halts (TM_from_str "1RB1RG_0RC0RE_0RD0RB_1LE1RA_0LF1RB_0LA1LE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17279_13 : ~halts (TM_from_str "1RB1RG_0RC0RE_0RD0RF_1LA0RG_1LF1RC_1LA---_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17279_14 : ~halts (TM_from_str "1RB1RG_0RC0RE_0RD1LG_0LE---_0LD1LF_1LB0LE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
