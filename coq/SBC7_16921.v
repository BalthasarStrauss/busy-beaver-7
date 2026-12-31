(* SBC7_16921.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16921) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16921_00 : ~halts (TM_from_str "1RB1RE_0LC---_1LD1RC_1RA0RE_1RF0LF_1LG1RG_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16921_01 : ~halts (TM_from_str "1RB1RE_0LC---_1LE1LD_1LC0LC_1LF0RA_1LG1RF_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_1RE1RD_1RC0RC_1RF0LA_1RG1LF_0LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_16921_02 : ~halts (TM_from_str "1RB1RE_0LC---_1LE1LD_1RA0RF_1LD1RG_0RE0LC_0RD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E G F [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16921_03 : ~halts (TM_from_str "1RB1RE_0LC---_1LG1LD_0RA0RF_1RF0LF_0RC0RB_0LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_16921_04 : ~halts (TM_from_str "1RB1RE_0LC---_1LG1LD_1RA0RF_1RD0LB_1LC1RG_1LE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_16921_05 : ~halts (TM_from_str "1RB1RE_0LC---_1LG1LD_1RA0RF_1RD0LB_1RG1RG_1LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16921_06 : ~halts (TM_from_str "1RB1RE_0LC---_1RA0LD_1LC1LD_1RF1RG_0RC0RE_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16921_07 : ~halts (TM_from_str "1RB1RE_0LC---_1RA0LD_1LC1LD_1RF1RG_0RC0RE_1LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16921_08 : ~halts (TM_from_str "1RB1RE_0LC---_1RA0LD_1LC1LF_1RF1RE_0RC1RG_1LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16921_09 : ~halts (TM_from_str "1RB1RE_0LC---_1RA0LD_1LC1LF_1RF1RE_0RC1RG_1LG0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16921_10 : ~halts (TM_from_str "1RB1RE_0LC---_1RA0LD_1LC1RD_1LA1RF_0RC0RG_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16921_11 : ~halts (TM_from_str "1RB1RE_0LC---_1RA0LD_1LC1RD_1LA1RF_0RC0RG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16921_12 : ~halts (TM_from_str "1RB1RE_0LC---_1RA0LD_1LC1RD_1LA1RF_0RC0RG_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16921_13 : ~halts (TM_from_str "1RB1RE_0LC---_1RA0LD_1LC1RD_1RF0RF_0RC0LG_0RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16921_14 : ~halts (TM_from_str "1RB1RE_0LC---_1RA0LD_1LC1RD_1RF1RF_0RC0RG_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
