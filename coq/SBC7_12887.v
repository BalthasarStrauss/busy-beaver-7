(* SBC7_12887.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12887) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12887_00 : ~halts (TM_from_str "1RB---_0LC1LD_1LD0RD_0LE0RD_1RF1LG_0RC0LD_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RD_1RD0LD_0RE0LD_1LF1RG_0LC0RD_0RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12887_01 : ~halts (TM_from_str "1RB---_0LC1LD_1LD0RD_0LE1LF_1RF1LG_0RC0LD_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RD_1RD0LD_0RE1RF_1LF1RG_0LC0RD_0RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12887_02 : ~halts (TM_from_str "1RB---_0LC1LD_1RC1RD_0RE0LB_1LA0RF_0RG0RA_0RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12887_03 : ~halts (TM_from_str "1RB---_0LC1LE_0LG0LD_1LA1LC_1RG0RF_0RF1RE_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RE_0RG0RD_1RA1RC_1LG0LF_0LF1LE_1RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12887_04 : ~halts (TM_from_str "1RB---_0LC1LF_0LD0LB_1RE1LG_0RF1RA_0RG0LE_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RF_0RD0RB_1LE1RG_0LF1LA_0LG0RE_1RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12887_05 : ~halts (TM_from_str "1RB---_0LC1LF_0RG0LD_0LE1LA_1RF1LB_0RG0RB_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RF_0LG0RD_0RE1RA_1LF1RB_0LG0LB_1RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12887_06 : ~halts (TM_from_str "1RB---_0LC1LG_1LD0RD_0RE0LG_1RF1LE_1LB0RG_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_1RD0LD_0LE0RG_1LF1RE_1RB0LG_1RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12887_07 : ~halts (TM_from_str "1RB---_0LC1LG_1RE1LD_0LE1LA_0RF0LG_1LB0RG_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_1LE1RD_0RE1RA_0LF0RG_1RB0LG_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12887_08 : ~halts (TM_from_str "1RB---_0LC1LG_1RG1LD_0LE1LA_0RF0LB_1LB0RB_0RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_1LG1RD_0RE1RA_0LF0RB_1RB0LB_0LD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12887_09 : ~halts (TM_from_str "1RB---_0LC1RA_1RD0LD_0RE1RB_1LB1RF_0RG0LB_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12887_10 : ~halts (TM_from_str "1RB---_0LC1RB_1LA1LD_0LE0RG_0RF0LG_1LB1LA_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LB_1RA1RD_0RE0LG_0LF0RG_1RB1RA_0RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12887_11 : ~halts (TM_from_str "1RB---_0LC1RB_1LB1LD_1RE0LE_0LG0RF_0RC1LA_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LB_1RB1RD_1LE0RE_0RG0LF_0LC1RA_1LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12887_12 : ~halts (TM_from_str "1RB---_0LC1RD_0RA1LD_0LE0RE_1LB1RF_0RG---_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12887_13 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA1RE_0RF0RG_1RB0LA_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12887_14 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA1RE_0RF0RG_1RG0LA_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
