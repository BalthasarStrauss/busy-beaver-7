(* SBC7_18977.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18977) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18977_00 : ~halts (TM_from_str "1RB0RD_1RC0LB_1LD---_0RF0LE_1RF0LB_0RG0LA_0LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18977_01 : ~halts (TM_from_str "1RB0RD_1RC0LC_0RD1LE_1LE0LF_0LB0RF_0RA0RG_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18977_02 : ~halts (TM_from_str "1RB0RD_1RC0LC_1LA1RD_0RF0LE_1LF1LG_1LC0RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RC_1RA1LD_0LF0RE_1RF1RG_1RC0LC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18977_03 : ~halts (TM_from_str "1RB0RD_1RC0LC_1LD0RA_1RG0LE_---0LF_1LD0LA_0LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18977_04 : ~halts (TM_from_str "1RB0RD_1RC0LC_1LD0RE_0LB0LA_1RF1RC_0RC0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18977_05 : ~halts (TM_from_str "1RB0RD_1RC0LC_1LD0RE_0LB0LA_1RF1RC_0RC0RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18977_06 : ~halts (TM_from_str "1RB0RD_1RC0LC_1RD1LF_0RE1LG_1LF1RC_0LC1RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18977_07 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LB---_0RG1LE_0LF0RA_1RD1RC_1LE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18977_08 : ~halts (TM_from_str "1RB0RD_1RC0LD_1LB---_1RG1LE_0LF1LA_1LD1RA_1RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F G [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18977_09 : ~halts (TM_from_str "1RB0RD_1RC0LD_1RD---_1LE0LF_1RG0LD_0RG1RD_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18977_10 : ~halts (TM_from_str "1RB0RD_1RC0LD_1RD0RF_1LB0LE_0RF1RD_1RA0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_18977_11 : ~halts (TM_from_str "1RB0RD_1RC0LD_1RD0RF_1LB0LE_0RF1RD_1RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_18977_12 : ~halts (TM_from_str "1RB0RD_1RC0LD_1RD0RF_1LB0LE_0RF1RD_1RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18977_13 : ~halts (TM_from_str "1RB0RD_1RC0LD_1RD0RF_1LB0LE_0RF1RD_1RA1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_18977_14 : ~halts (TM_from_str "1RB0RD_1RC0LD_1RD0RF_1LB0LE_0RG1RD_1RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.
