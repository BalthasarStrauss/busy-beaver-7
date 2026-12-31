(* SBC7_20162.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20162) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20162_00 : ~halts (TM_from_str "1RB1RD_1LC---_0LE0RD_0RE0RC_1LF1RG_0LG1LA_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_20162_01 : ~halts (TM_from_str "1RB1RD_1LC---_0LE1LD_0LE0RG_1LF0LC_1LG0LA_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_0RE1RD_0RE0LG_1RF0RC_1RG0RA_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_20162_02 : ~halts (TM_from_str "1RB1RD_1LC---_0LE1LD_0LE0RG_1LF0LC_1LG1LB_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_0RE1RD_0RE0LG_1RF0RC_1RG1RB_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E C [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20162_03 : ~halts (TM_from_str "1RB1RD_1LC---_0LF0LD_0RE0RG_1LD1RF_1RG0LG_0RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F E G [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20162_04 : ~halts (TM_from_str "1RB1RD_1LC---_0LF0LD_0RE0RG_1RF0LD_1RG0LG_0RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F E G [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20162_05 : ~halts (TM_from_str "1RB1RD_1LC---_0LF0LD_0RE0RG_1RF1RF_1RG0LG_0RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F E G [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_20162_06 : ~halts (TM_from_str "1RB1RD_1LC---_0LF1RA_0RE0LE_1RF0RA_0LG0LG_1RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B D [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=101011 d1=011011 d1a=- *)
Lemma sbc7_20162_07 : ~halts (TM_from_str "1RB1RD_1LC---_0RA1LD_0LE0RG_1LF1LB_1LC0LF_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_0LA1RD_0RE0LG_1RF1RB_1RC0RF_0LA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C F [0] [1] [1;0;0] [1] [1;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=101011 d1=011011 d1a=- *)
Lemma sbc7_20162_08 : ~halts (TM_from_str "1RB1RD_1LC---_0RA1LD_0LE0RG_1LF1LB_1LG0LB_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_0LA1RD_0RE0LG_1RF1RB_1RG0RB_0LA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C F [0] [1] [1;0;0] [1] [1;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=110101 d1=101101 d1a=1 *)
Lemma sbc7_20162_09 : ~halts (TM_from_str "1RB1RD_1LC---_0RA1LD_0LE0RG_1LF1LB_1RD0LB_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_0LA1RD_0RE0LG_1RF1RB_1LD0RB_0LA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D B [1] [1] [0;0;1] [1] [1;1;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20162_10 : ~halts (TM_from_str "1RB1RD_1LC---_0RA1LD_0RE1LG_1LG1RF_1RC0LD_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_20162_11 : ~halts (TM_from_str "1RB1RD_1LC---_0RC1LD_0LE0RG_1LF0LD_1LG1LB_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_0LC1RD_0RE0LG_1RF0RD_1RG1RB_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E C [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20162_12 : ~halts (TM_from_str "1RB1RD_1LC---_0RD0LC_1RE0RC_0RF0RD_1RA0LG_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G E C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20162_13 : ~halts (TM_from_str "1RB1RD_1LC---_0RE0RA_1LE0RF_0LF0LC_1RE0LG_1RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B F [0] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20162_14 : ~halts (TM_from_str "1RB1RD_1LC---_0RF0RD_1RC0RE_0LB1RC_1RA0LG_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
