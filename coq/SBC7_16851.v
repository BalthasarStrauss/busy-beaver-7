(* SBC7_16851.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16851) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16851_00 : ~halts (TM_from_str "1RB1RD_1LB0LC_1RD0LF_0RE0RF_0LA1RC_0RE0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16851_01 : ~halts (TM_from_str "1RB1RD_1LB0RC_1LE1RD_0RE0LF_1LA0RG_0RC0LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_16851_02 : ~halts (TM_from_str "1RB1RD_1LB1LC_0LD0LE_0RA0LG_0LF---_1RD1RF_0RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RB1RC_0RD0RE_0LA0RG_0RF---_1LD1LF_0LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B D [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16851_03 : ~halts (TM_from_str "1RB1RD_1LB1LC_0RA1LE_1RC0LC_0LD0RF_0RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16851_04 : ~halts (TM_from_str "1RB1RD_1LB1LC_0RA1LE_1RC0LC_0LD0RF_0RC0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D C A [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16851_05 : ~halts (TM_from_str "1RB1RD_1LB1LC_0RA1LE_1RF0LC_0LD1RG_0RA0RE_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16851_06 : ~halts (TM_from_str "1RB1RD_1LB1LC_1LD1LF_1RA0LE_0LC0RD_0RB1LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RB1RC_1RD1RF_1LA0RE_0RC0LD_0LB1RG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D C [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16851_07 : ~halts (TM_from_str "1RB1RD_1LB1LC_1LD1LF_1RA0LE_0LC0RD_1LD1LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RB1RC_1RD1RF_1LA0RE_0RC0LD_1RD1RG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D C [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_16851_08 : ~halts (TM_from_str "1RB1RD_1LB1LC_1RA0LE_0LE0LB_1LF0RC_1RD0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RB1RC_1LA0RE_0RE0RB_1RF0LC_1LD0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_16851_09 : ~halts (TM_from_str "1RB1RD_1LB1LC_1RA0LE_0LE0LB_1LF0RC_1RD1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RB1RC_1LA0RE_0RE0RB_1RF0LC_1LD1RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G E [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_16851_10 : ~halts (TM_from_str "1RB1RD_1LB1RC_0RF1LD_0LG1RE_---0RB_1LG1RA_0LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C A [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=001111 d1=101111 d1a=1 *)
Lemma sbc7_16851_11 : ~halts (TM_from_str "1RB1RD_1LC---_0LD1RC_1RF0LE_0RG0RB_1RA1RE_1LB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D A G [0] [1] [1;0] [1] [0;0;1;1;1;1] [1;0;1;1;1;1] [1;0;1;0;1;0] [1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16851_12 : ~halts (TM_from_str "1RB1RD_1LC---_0LE0RD_0RG0LB_1RF0LF_0RA0LA_1RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16851_13 : ~halts (TM_from_str "1RB1RD_1LC---_0LE0RD_0RG0LB_1RF0LF_0RA0LB_1RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16851_14 : ~halts (TM_from_str "1RB1RD_1LC---_0LE0RD_0RG0LB_1RF0LF_0RA0LC_1RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
