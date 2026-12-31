(* SBC7_14308.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14308) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14308_00 : ~halts (TM_from_str "1RB0LG_0LB1RC_0LD1LE_0LA0RE_1RF0LD_1LA1RC_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB1LC_0RD1RE_0RA0LE_1LF0RD_1RA1LC_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_14308_01 : ~halts (TM_from_str "1RB0LG_0LB1RC_1LC1LD_1RE1LF_---0RF_0LA1RA_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB1LC_1RC1RD_1LE1RF_---0LF_0RA1LA_1RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14308_02 : ~halts (TM_from_str "1RB0LG_0LB1RC_1RD1RE_0RE0RC_1RF0LD_0LA---_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14308_03 : ~halts (TM_from_str "1RB0LG_0LC---_0LA1LD_1RE0LE_0RF0RE_1LC0RC_0RG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC---_0RA1RD_1LE0RE_0LF0LE_1RC0LC_0LG0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E G [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14308_04 : ~halts (TM_from_str "1RB0LG_0LC---_0LA1RD_0RE0LC_0RF0RD_1LB1RA_0LD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14308_05 : ~halts (TM_from_str "1RB0LG_0LC---_0LA1RD_0RE0LC_0RF0RD_1LB1RA_0LD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14308_06 : ~halts (TM_from_str "1RB0LG_0LC---_0LA1RD_0RE0LC_0RF0RD_1LB1RA_0LD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14308_07 : ~halts (TM_from_str "1RB0LG_0LC---_0LA1RD_0RE0LC_0RF0RD_1LB1RA_0LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14308_08 : ~halts (TM_from_str "1RB0LG_0LC---_0LA1RD_0RE0RE_0RF0RD_1LB1RA_0LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14308_09 : ~halts (TM_from_str "1RB0LG_0LC---_0LA1RD_0RE0RG_0RF0RD_1LB1RA_0LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=100001 d1=100101 d1a=- *)
Lemma sbc7_14308_10 : ~halts (TM_from_str "1RB0LG_0LC---_0LA1RD_0RE0RG_0RF0RD_1LB1RA_1LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B E [0] [1] [0;1;0] [1] [1;0;0;0;0;1] [1;0;0;1;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_14308_11 : ~halts (TM_from_str "1RB0LG_0LC---_0LA1RD_1RE0RF_1LC0RC_1LC0RA_1LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B E [0] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_14308_12 : ~halts (TM_from_str "1RB0LG_0LC---_0LA1RD_1RE0RF_1LC1RD_1LC0RA_1LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B E [0] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14308_13 : ~halts (TM_from_str "1RB0LG_0LC---_0LA1RD_1RE1LD_1RF1RG_0RG0RB_1LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14308_14 : ~halts (TM_from_str "1RB0LG_0LC---_0LD0RC_1LE1RG_1LF0LB_1RD1RA_0RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
