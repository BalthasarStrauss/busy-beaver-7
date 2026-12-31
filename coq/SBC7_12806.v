(* SBC7_12806.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12806) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12806_00 : ~halts (TM_from_str "1RB0LA_0LC0RD_1LG0RD_1RE---_1LF0RF_0RB0LC_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12806_01 : ~halts (TM_from_str "1RB0LA_0LC0RE_1RE1LD_0LC0RA_0RF---_1LB1RG_0RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12806_02 : ~halts (TM_from_str "1RB0LA_0LC0RE_1RE1LD_1RB0LD_1RF---_1LA0RG_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12806_03 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RF0LD_0RE1RE_1LA0RG_1RE---_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12806_04 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RF0RD_0LE0RB_1LA1RG_1RE---_1LC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=01110 d1=01111 d1a=- *)
Lemma sbc7_12806_05 : ~halts (TM_from_str "1RB0LA_0LC1LF_0LD1LB_0RE1RD_0RA0RG_---1LG_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G D [1] [0] [0;1] [0] [0;1;1;1;0] [0;1;1;1;1] [0;1;1;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_12806_06 : ~halts (TM_from_str "1RB0LA_0LC1LF_0RE1LD_1LE1LB_1RF0LA_1RA0RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1RF_0LE1RD_1RE1RB_1LF0RA_1LA0LG_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A F [1] [0] [0] [0] [0;1;1;0] [0;0;1;0] [0;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12806_07 : ~halts (TM_from_str "1RB0LA_0LC1LG_0LD1LC_1RD1RE_0RA0RF_1LG0RB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12806_08 : ~halts (TM_from_str "1RB0LA_0LC1RE_1LA1RD_0RB---_0RF0RD_1LF1RG_0LE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12806_09 : ~halts (TM_from_str "1RB0LA_0LC1RE_1LA1RD_0RB0LF_0RF---_0LG0RD_1RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12806_10 : ~halts (TM_from_str "1RB0LA_0LC1RE_1LA1RD_0RB1LG_0RF---_1LF0RD_1RG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12806_11 : ~halts (TM_from_str "1RB0LA_0RC---_1LD1RG_1LE0RB_0RA1RF_0RC0LF_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12806_12 : ~halts (TM_from_str "1RB0LA_0RC---_1RD0RA_1LE1LC_1RB0LF_1LG0RA_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1LD0LA_1RE1RC_1LB0RF_1RG0LA_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12806_13 : ~halts (TM_from_str "1RB0LA_0RC---_1RD0RA_1LE1LC_1RB0LF_1LG0RE_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1LD0LA_1RE1RC_1LB0RF_1RG0LE_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12806_14 : ~halts (TM_from_str "1RB0LA_0RC0LA_0LD0RG_1LE0RB_1RC0LF_1LE0RA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
