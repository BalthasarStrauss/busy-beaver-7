(* SBC7_14700.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14700) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14700_00 : ~halts (TM_from_str "1RB0RC_1RC0LF_0RD0RG_1LE1RB_0LB0RA_0RD1RE_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14700_01 : ~halts (TM_from_str "1RB0RC_1RC0LF_0RD0RG_1LE1RB_0LB0RA_1RG1LE_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14700_02 : ~halts (TM_from_str "1RB0RC_1RC0LF_0RD1LG_1LE1RB_0LB0RA_0RD1RE_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14700_03 : ~halts (TM_from_str "1RB0RC_1RC0LF_0RD1LG_1RE0LF_1LB---_0RA1LE_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14700_04 : ~halts (TM_from_str "1RB0RC_1RC0LF_0RD1LG_1RE1RB_1LB---_0RA1LE_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14700_05 : ~halts (TM_from_str "1RB0RC_1RC0LF_0RD1RG_1LE1RB_0LB0RA_0RD1LE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14700_06 : ~halts (TM_from_str "1RB0RC_1RC0LF_1LD0RG_0RG1RE_1RA1LB_1RD1LF_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14700_07 : ~halts (TM_from_str "1RB0RC_1RC0LF_1LD1LF_1RE0LA_1RC0LE_---0RG_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14700_08 : ~halts (TM_from_str "1RB0RC_1RC0LF_1LD1LF_1RE0LA_1RC0LE_---0RG_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14700_09 : ~halts (TM_from_str "1RB0RC_1RC0LF_1RD1LG_1LE0LG_0LB0LB_0RD0LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14700_10 : ~halts (TM_from_str "1RB0RC_1RC0LG_0RD0RD_1LE1RB_1LF---_0LB0RA_0RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14700_11 : ~halts (TM_from_str "1RB0RC_1RC0LG_1LA1LD_0LE0RD_1RB1LF_0LB1LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0RG_1RA1RD_0RE0LD_1LB1RF_0RB1RD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14700_12 : ~halts (TM_from_str "1RB0RC_1RC0LG_1LA1LD_0LE0RD_1RB1LF_0LB1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0RG_1RA1RD_0RE0LD_1LB1RF_0RB1RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=110 d1=100 d1a=- *)
Lemma sbc7_14700_13 : ~halts (TM_from_str "1RB0RC_1RC0LG_1LD0RG_1RF1LE_1LC0LF_0RF1RA_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C A [1] [0] [1] [0] [1;1;0] [1;0;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14700_14 : ~halts (TM_from_str "1RB0RC_1RC0LG_1LD1RF_0LE1LD_1RE1RF_0RB0RA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
