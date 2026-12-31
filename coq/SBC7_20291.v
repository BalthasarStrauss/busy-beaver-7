(* SBC7_20291.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20291) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_20291_00 : ~halts (TM_from_str "1RB1RF_0LC1RE_1LA0LD_1LC1RC_---0LF_1RD0RG_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D D F [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20291_01 : ~halts (TM_from_str "1RB1RF_0LC1RE_1RB0LD_1LC1RD_1RF---_0RC0RG_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20291_02 : ~halts (TM_from_str "1RB1RF_0LC1RE_1RD0LB_0RE1RA_1LC---_0RC0RG_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20291_03 : ~halts (TM_from_str "1RB1RF_0LC1RE_1RE1LD_1LB0RB_0LA0LF_0RD0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LE_1LE1RD_1RB0LB_0RA0RF_0LD0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20291_04 : ~halts (TM_from_str "1RB1RF_0LC1RF_0LB1LD_1LE0LG_1RA0RC_0RE0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20291_05 : ~halts (TM_from_str "1RB1RF_0LC1RF_0LD1LC_1RE1RB_1RB---_0RD0RG_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20291_06 : ~halts (TM_from_str "1RB1RF_0LC1RF_0LD1LC_1RE1RB_1RB---_0RD0RG_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_20291_07 : ~halts (TM_from_str "1RB1RF_0LC1RF_0RA1LD_0LE0RA_0LF0RG_1RD0RE_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A F [0] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_20291_08 : ~halts (TM_from_str "1RB1RF_0LC1RF_0RA1LD_0LE0RA_0LF1RE_1RD0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A F [0] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0010 d1a=1 *)
Lemma sbc7_20291_09 : ~halts (TM_from_str "1RB1RF_0LC1RF_1RA1LD_0LE0RA_1LB0LG_0RD0RE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [1;0] [1] [0;0;1;1] [0;0;1;0] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0010 d1a=1 *)
Lemma sbc7_20291_10 : ~halts (TM_from_str "1RB1RF_0LC1RF_1RA1LD_0LE0RA_1LB0RD_0RD0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [1;0] [1] [0;0;1;1] [0;0;1;0] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0010 d1a=1 *)
Lemma sbc7_20291_11 : ~halts (TM_from_str "1RB1RF_0LC1RF_1RA1LD_0LE0RA_1LB0RG_0RD0RE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [1;0] [1] [0;0;1;1] [0;0;1;0] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0010 d1a=1 *)
Lemma sbc7_20291_12 : ~halts (TM_from_str "1RB1RF_0LC1RF_1RA1LD_0LE0RA_1RD1LB_0RD0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [1;0] [1] [0;0;1;1] [0;0;1;0] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=0011 d1a=01 *)
Lemma sbc7_20291_13 : ~halts (TM_from_str "1RB1RF_0LC1RF_1RC1LD_0LE0RA_0LF1LB_1RD0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [0;1] [1] [1;0;1;1] [0;0;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0001 d1a=01 *)
Lemma sbc7_20291_14 : ~halts (TM_from_str "1RB1RF_0LC1RF_1RC1LD_0LE0RA_1LB0LG_0RD0RE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [0;1] [1] [1;0;0;1] [0;0;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
