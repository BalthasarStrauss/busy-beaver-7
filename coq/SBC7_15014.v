(* SBC7_15014.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15014) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15014_00 : ~halts (TM_from_str "1RB0RF_1LC---_0RF1LD_1LE0RC_1RA0LC_1RE1RG_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15014_01 : ~halts (TM_from_str "1RB0RF_1LC---_0RF1LD_1LE0RC_1RA0LC_1RE1RG_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_15014_02 : ~halts (TM_from_str "1RB0RF_1LC---_0RG0LD_1LE0RB_1RA1LF_0LC1RC_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0LG0RD_1RE0LB_1LA1RF_0RC1LC_1RD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15014_03 : ~halts (TM_from_str "1RB0RF_1LC---_1LD1LC_1RE0LG_1RA0RF_0RE0LF_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1RD1RC_1LE0RG_1LA0LF_0LE0RF_0RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_15014_04 : ~halts (TM_from_str "1RB0RF_1LC---_1LE0RD_0RE0RC_0LF1RA_0LG0LE_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1RE0LD_0LE0LC_0RF1LA_0RG0RE_1RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F C [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15014_05 : ~halts (TM_from_str "1RB0RF_1LC---_1LE0RD_0RF1LC_1RA0LD_1RE1RG_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15014_06 : ~halts (TM_from_str "1RB0RF_1LC---_1LE0RD_0RF1LC_1RA0LD_1RE1RG_0RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15014_07 : ~halts (TM_from_str "1RB0RF_1LC---_1LF0LD_0RE1RG_0LC0LB_1RD1LE_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1RF0RD_0LE1LG_0RC0RB_1LD1RE_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15014_08 : ~halts (TM_from_str "1RB0RF_1LC---_1LF1LD_0RE1RG_1RB0LB_1RD1LF_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15014_09 : ~halts (TM_from_str "1RB0RF_1LC---_1LF1RD_1RG0LE_0RA1LF_0LD0RG_0RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15014_10 : ~halts (TM_from_str "1RB0RF_1LC---_1RA0LD_0LE0RC_0RF0LB_1RG0LA_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1LA0RD_0RE0LC_0LF0RB_1LG0RA_1RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15014_11 : ~halts (TM_from_str "1RB0RF_1LC---_1RA1LD_1RC0LE_1LC1RG_1RE0RF_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_15014_12 : ~halts (TM_from_str "1RB0RF_1LC---_1RC0LD_0LE1RB_1LF1LG_0RG0LB_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1LC0RD_0RE1LB_1RF1RG_0LG0RB_1LA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C E [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15014_13 : ~halts (TM_from_str "1RB0RF_1LC---_1RD0LD_0LE1RF_1RF0LB_1LG1LC_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1LD0RD_0RE1LF_1LF0RB_1RG1RC_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15014_14 : ~halts (TM_from_str "1RB0RF_1LC---_1RF0LD_0RE0LF_0LC0RB_0RG0LA_0LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
