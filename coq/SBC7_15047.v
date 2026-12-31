(* SBC7_15047.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15047) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15047_00 : ~halts (TM_from_str "1RB0RF_1LC1LG_0RA0LD_1LE---_1RA0LF_0LC0RA_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RG_0LA0RD_1RE---_1LA0RF_0RC0LA_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15047_01 : ~halts (TM_from_str "1RB0RF_1LC1LG_0RA0LD_1LE---_1RA0LF_0LC0RE_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RG_0LA0RD_1RE---_1LA0RF_0RC0LE_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15047_02 : ~halts (TM_from_str "1RB0RF_1LC1LG_0RA0LD_1LE---_1RA0LF_0LC0RF_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RG_0LA0RD_1RE---_1LA0RF_0RC0LF_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15047_03 : ~halts (TM_from_str "1RB0RF_1LC1LG_0RA0LD_1LE---_1RA0LF_0LC1RB_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RG_0LA0RD_1RE---_1LA0RF_0RC1LB_1RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15047_04 : ~halts (TM_from_str "1RB0RF_1LC1LG_0RD0LB_1LE0LD_1RA0LB_0RA---_0RG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=011101 d1=011111 d1a=- *)
Lemma sbc7_15047_05 : ~halts (TM_from_str "1RB0RF_1LC1LG_0RE0RD_1LA0LC_1LF1RA_0LD1RE_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RG_0LE0LD_1RA0RC_1RF1LA_0RD1LE_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C B [1] [0] [0;1;1] [0] [0;1;1;1;0;1] [0;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_15047_06 : ~halts (TM_from_str "1RB0RF_1LC1LG_1LD1LC_1RE0LB_---0RF_0LF1RA_0RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RG_1RD1RC_1LE0RB_---0LF_0RF1LA_0LF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_15047_07 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RA0LD_1LE0LG_1LB---_1RA1RG_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RG_1LA0RD_1RE0RG_1RB---_1LA1LG_0LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [1;0;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15047_08 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RA1LD_0RE0LC_0LB0LE_0RC---_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RG_1LA1RD_0LE0RC_0RB0RE_0LC---_0RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15047_09 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RD0LB_0LA0RE_1RA0LD_0RD---_0RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15047_10 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RD0LB_0LA0RE_1RA0LD_0RD---_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15047_11 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RD0LB_0LA0RE_1RA1LG_0RD---_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15047_12 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RD0LB_0LA0RE_1RA1RF_0RD0LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15047_13 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RD0LB_0RB0RE_1RA0LB_0RD---_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15047_14 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RD0LB_0RB0RE_1RA0LB_0RD---_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
