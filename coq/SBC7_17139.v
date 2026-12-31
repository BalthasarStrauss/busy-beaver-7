(* SBC7_17139.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17139) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17139_00 : ~halts (TM_from_str "1RB1RF_0LC0RE_0RE0LD_1LA1LF_1LD0RD_0RE0LG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LE_0LE0RD_1RA1RF_1RD0LD_0LE0RG_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17139_01 : ~halts (TM_from_str "1RB1RF_0LC0RE_0RG0RD_1LA---_1LD1RC_0RE0LF_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17139_02 : ~halts (TM_from_str "1RB1RF_0LC0RE_0RG0RD_1LA---_1LD1RC_0RE0LF_1LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17139_03 : ~halts (TM_from_str "1RB1RF_0LC0RE_1LA0LD_0RB1RF_1RC---_0RG1LC_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17139_04 : ~halts (TM_from_str "1RB1RF_0LC0RE_1LA0RD_0RB0LC_1RC---_1LD0LG_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17139_05 : ~halts (TM_from_str "1RB1RF_0LC0RE_1LA0RD_0RB0LC_1RC0RG_1RG0LF_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17139_06 : ~halts (TM_from_str "1RB1RF_0LC0RE_1LA0RD_0RB0LF_1RC---_1LG1LC_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17139_07 : ~halts (TM_from_str "1RB1RF_0LC0RE_1LA0RD_0RB0LG_1RC---_0RD1LD_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17139_08 : ~halts (TM_from_str "1RB1RF_0LC0RE_1LA0RD_0RB1RF_1RC---_0RG1LG_0LG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17139_09 : ~halts (TM_from_str "1RB1RF_0LC0RE_1LA0RD_0RE---_1LC1RF_0RC0LG_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_17139_10 : ~halts (TM_from_str "1RB1RF_0LC0RE_1RA0LD_1LA0LF_1LC1LB_0RA1RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_17139_11 : ~halts (TM_from_str "1RB1RF_0LC0RE_1RA0LD_1LA1LB_1LC1LB_0RA0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_17139_12 : ~halts (TM_from_str "1RB1RF_0LC0RE_1RA0LD_1LA1LB_1LC1LB_0RA1RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17139_13 : ~halts (TM_from_str "1RB1RF_0LC0RE_1RA0LD_1LA1RE_1LC---_0RC0RG_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_17139_14 : ~halts (TM_from_str "1RB1RF_0LC0RE_1RD0RC_1LE0RB_0RC0LF_0LG0RB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [1] [1;1;0] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] [0;0;1] [0;0;0;1] 15000%N. Qed.
