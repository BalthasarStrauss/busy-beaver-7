(* SBC7_17161.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17161) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17161_00 : ~halts (TM_from_str "1RB1RF_0RC0RA_0RD1RE_1LE0RG_1LA---_0RD0LG_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A A D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17161_01 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD0LD_1LE---_0LG0RF_0RD0LB_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17161_02 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD0LG_1RE1LE_1LB0RD_1LC0RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD0RG_1LE1RE_1RB0LD_1RC0LD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F G E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17161_03 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD0LG_1RE1LE_1LB0RD_1LE0RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD0RG_1LE1RE_1RB0LD_1RE0LD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17161_04 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD---_1LE0LC_0RB1LA_0RG0LF_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A A G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17161_05 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD---_1LE0LF_0RB1LA_0RG0LF_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A A G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17161_06 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD---_1LE0RG_1LA0RF_0RD0LF_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A A D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17161_07 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD---_1LE0RG_1LA0RF_0RD0LF_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A A D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17161_08 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD---_1LE0RG_1LA0RF_0RD0LF_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A A D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17161_09 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD---_1LE0RG_1LA0RF_0RD0LF_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A A D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17161_10 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD---_1LE0RG_1LA1LA_0RD0LF_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A A D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17161_11 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD---_1LE0RG_1LA1LA_0RD0LF_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17161_12 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD---_1LE0RG_1LA1LF_0RD0LF_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A A D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17161_13 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD---_1LE0RG_1LA1LF_0RD0LF_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A A D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17161_14 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD---_1LE0RG_1LA1LF_0RD0LF_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A A D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
