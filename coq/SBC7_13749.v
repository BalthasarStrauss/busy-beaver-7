(* SBC7_13749.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13749) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_13749_00 : ~halts (TM_from_str "1RB0LD_1RC0LD_0RD0RF_1LE0RB_0LA0LG_1RG---_1LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [1] [0;0] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_13749_01 : ~halts (TM_from_str "1RB0LD_1RC0LD_0RD0RF_1LE0RB_0LA0LG_1RG---_1LB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [1] [0;0] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13749_02 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LA0RC_1LE0RB_1LG0LF_0LG---_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RD_1RA0LC_1RE0LB_1RG0RF_0RG---_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13749_03 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LA0RC_1RE0RB_0LE1LF_1LB0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RD_1RA0LC_1LE0LB_0RE1RF_1RB0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13749_04 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LA0RE_1LF0RB_1LA0RC_1LB0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RD_1RA0LE_1RF0LB_1RA0LC_1RB0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13749_05 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LA0RE_1LF0RB_1RC0RC_1LB0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RD_1RA0LE_1RF0LB_1LC0LC_1RB0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_13749_06 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LD1RF_0RE1RD_1LF1RC_0LG---_0RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13749_07 : ~halts (TM_from_str "1RB0LD_1RC0LD_1RD0LF_1LE1LG_0LA1LE_---0RA_1RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RD_1LD0RF_1RE1RG_0RA1RE_---0LA_1LC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13749_08 : ~halts (TM_from_str "1RB0LD_1RC0LD_1RD0LG_1LE1RC_0LA0LF_---1LG_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C D [0] [1] [1;0;0] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13749_09 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA0RA_0LG0LC_---0RF_0RB0LC_1RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13749_10 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA0RA_1LG0LC_1RC0RF_0RE---_1RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13749_11 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA0RC_1LF1LE_1LF0RB_1LB0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RE_1RA0LC_1RF1RE_1RF0LB_1RB0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13749_12 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA0RD_1RB1LA_---1LF_1RF1RG_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13749_13 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA0RE_0RC0LB_0RG1RF_0RG---_0LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13749_14 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA0RE_1RE0LB_0RF1LG_0LB1RD_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
