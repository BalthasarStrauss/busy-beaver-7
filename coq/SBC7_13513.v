(* SBC7_13513.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13513) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13513_00 : ~halts (TM_from_str "1RB0LC_1LC---_0RD0RA_1LE1RG_0LF0RC_1RC0LA_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13513_01 : ~halts (TM_from_str "1RB0LC_1LC---_0RD0RA_1LE1RG_0LF0RC_1RC0LA_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13513_02 : ~halts (TM_from_str "1RB0LC_1LC---_0RE1RD_0LA0RE_1LD1RF_0RG1RB_0LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13513_03 : ~halts (TM_from_str "1RB0LC_1LC---_0RE1RD_0LA0RE_1LF1RG_0LA0RC_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13513_04 : ~halts (TM_from_str "1RB0LC_1LC---_0RF1LD_1RE1RA_0RG1LA_0LD0RE_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13513_05 : ~halts (TM_from_str "1RB0LC_1LC---_0RG1RD_1RE0RE_0LF0RF_1RC0LA_1LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13513_06 : ~halts (TM_from_str "1RB0LC_1LC---_1LE0RD_0RA0RE_1LF1RC_1RG0LG_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D C [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_13513_07 : ~halts (TM_from_str "1RB0LC_1LC---_1LF0RD_0LG1RE_0RC1LA_0LG0LE_1RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC---_1RF0LD_0RG1LE_0LC1RA_0RG0RE_1LE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C E [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13513_08 : ~halts (TM_from_str "1RB0LC_1LC---_1RA1RD_0RE0LD_1LB1RF_0RG0RB_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13513_09 : ~halts (TM_from_str "1RB0LC_1LC---_1RA1RD_0RE0LD_1LB1RF_0RG1RA_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13513_10 : ~halts (TM_from_str "1RB0LC_1LC---_1RA1RD_0RE0LD_1LB1RF_0RG1RB_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13513_11 : ~halts (TM_from_str "1RB0LC_1LC---_1RA1RD_0RE0LD_1LF1RG_1LC0RD_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13513_12 : ~halts (TM_from_str "1RB0LC_1LC---_1RA1RD_0RE0LD_1LF1RG_1LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13513_13 : ~halts (TM_from_str "1RB0LC_1LC---_1RA1RD_0RE0LD_1LF1RG_1LC0RD_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13513_14 : ~halts (TM_from_str "1RB0LC_1LC---_1RB0RD_0RG1LE_0LF0RC_1RD0LA_1RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
