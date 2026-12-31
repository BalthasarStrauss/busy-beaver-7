(* SBC7_17102.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17102) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111001 d1=101001 d1a=- *)
Lemma sbc7_17102_00 : ~halts (TM_from_str "1RB1RE_1RC0LF_0RD1RB_1LE0RA_0LB---_0LC1LG_1LC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [1;1;1;0;0;1] [1;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17102_01 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD---_0LA0RA_1LE0RF_0RG1LG_0LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17102_02 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD1RF_1LA0RE_0RC0LE_0RD1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_17102_03 : ~halts (TM_from_str "1RB1RE_1RC0LF_1RD0LA_0LE---_0RG1RF_1LB0LE_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E D [0] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17102_04 : ~halts (TM_from_str "1RB1RE_1RC0LF_1RD0LA_0LE---_0RG1RF_1LB0LE_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17102_05 : ~halts (TM_from_str "1RB1RE_1RC0LF_1RD0LA_1LE---_0RG1RF_1LB0LE_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17102_06 : ~halts (TM_from_str "1RB1RE_1RC0LF_1RD0RA_1LE---_0RG1LB_0RA1LG_1LB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17102_07 : ~halts (TM_from_str "1RB1RE_1RC0LF_1RD0RD_0LE---_0RG1RF_1LB0LE_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_17102_08 : ~halts (TM_from_str "1RB1RE_1RC0LF_1RD0RD_0LE---_0RG1RF_1LB0LE_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_17102_09 : ~halts (TM_from_str "1RB1RE_1RC0LF_1RD0RG_0LE---_0RG1RF_1LB0LE_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E D [0] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17102_10 : ~halts (TM_from_str "1RB1RE_1RC0LF_1RD0RG_0LE---_0RG1RF_1LB0LE_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17102_11 : ~halts (TM_from_str "1RB1RE_1RC0LF_1RD0RG_1LE---_0RG1RF_1LB0LE_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17102_12 : ~halts (TM_from_str "1RB1RE_1RC0LG_0LD1RE_0LA1LD_0RB0RF_1RA0RA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17102_13 : ~halts (TM_from_str "1RB1RE_1RC0LG_0LD1RE_0LA1LD_0RB0RF_1RA0RA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17102_14 : ~halts (TM_from_str "1RB1RE_1RC0LG_1LD0RA_1LA1RD_---1LF_1LB1LG_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0RG_1RD0LA_1RA1LD_---1RF_1RB1RG_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.
