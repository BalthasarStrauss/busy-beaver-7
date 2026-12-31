(* SBC7_15533.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15533) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15533_00 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD1RE_0LA0LG_0LF0RE_1LB1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD1LE_0RA0RG_0RF0LE_1RB1LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15533_01 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD1RE_0LA0LG_0LF1LB_---0RG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD1LE_0RA0RG_0RF1RB_---0LG_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=000011 d1=010011 d1a=01 *)
Lemma sbc7_15533_02 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD1RE_0LA0LG_0RA1LB_---0RD_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD1LE_0RA0RG_0LA1RB_---0LD_0RG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C D [0] [1] [0;1] [1] [0;0;0;0;1;1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;1] [0;0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15533_03 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD1RE_0LA0LG_0RC1LB_---0RG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD1LE_0RA0RG_0LC1RB_---0LG_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_15533_04 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD1RE_0LA0RG_0RF1LB_0LD0RD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD1LE_0RA0LG_0LF1RB_0RD0LD_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D C [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15533_05 : ~halts (TM_from_str "1RB1LC_0RC0RF_1RD0LD_1RE1LD_0LD1RA_1RB0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15533_06 : ~halts (TM_from_str "1RB1LC_0RC0RF_1RD0LD_1RE1LD_0LD1RA_1RB1RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15533_07 : ~halts (TM_from_str "1RB1LC_0RC0RF_1RD1LD_1RE1RA_0LA0LA_1RB1RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15533_08 : ~halts (TM_from_str "1RB1LC_0RC0RF_1RD1LD_1RE1RA_0LC0LA_1RB0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_15533_09 : ~halts (TM_from_str "1RB1LC_0RC0RF_1RD1LE_0LA1LD_0RB---_1RG0RD_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1LD1RE_0RA1RD_0LB---_1LG0LD_1RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0111 d1a=0111 *)
Lemma sbc7_15533_10 : ~halts (TM_from_str "1RB1LC_0RC0RG_0LC1RD_1LE0RF_1RF0LD_0RA1RA_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E B [0] [1] [1;0] [1] [0;1;0;0] [0;1;1;1] [1;0;1;0] [0;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_15533_11 : ~halts (TM_from_str "1RB1LC_0RC0RG_0LD0LA_1RE0RD_1RF0LE_1LC0RB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15533_12 : ~halts (TM_from_str "1RB1LC_0RC0RG_0LD0LA_1RE1RD_1RF0LA_1LC0RB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_15533_13 : ~halts (TM_from_str "1RB1LC_0RC0RG_0LD0RA_1LE0RA_0LG1LF_1LC---_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LG_0RD0LA_1RE0LA_0RG1RF_1RC---_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;0] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_15533_14 : ~halts (TM_from_str "1RB1LC_0RC0RG_0LD0RA_1LE0RG_0LG1LF_1LC---_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LG_0RD0LA_1RE0LG_0RG1RF_1RC---_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;0] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
