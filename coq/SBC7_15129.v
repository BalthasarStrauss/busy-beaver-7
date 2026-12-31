(* SBC7_15129.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15129) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15129_00 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD1RA_0LE---_1LF1RE_1RC0LE_1LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15129_01 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD1RA_1LE---_1RC0LF_1LE1RD_1LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15129_02 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD1RA_1LE---_1RC0LF_1LE1RF_1LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15129_03 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD1RC_1RE0LE_0RF1LB_1LC1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_15129_04 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD1RF_1LE0LB_0LA1LE_0LB1RD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LA_0RD1LF_1RE0RB_0RA1RE_0RB1LD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_15129_05 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD1RF_1LE0LB_0LA1LE_1RC1RD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LA_0RD1LF_1RE0RB_0RA1RE_1LC1LD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_15129_06 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD1RF_1LE0LC_0LA1LE_0LB1RD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LA_0RD1LF_1RE0RC_0RA1RE_0RB1LD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15129_07 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD1RF_1LE0RG_1RC0LD_1RB---_1LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15129_08 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD1RF_1LE1RD_1RC0LD_1RB---_1LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15129_09 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD1RF_1RC0LE_1LD1RE_1RB---_1LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15129_10 : ~halts (TM_from_str "1RB0RG_0RC0RA_0RD0LB_0LE1RA_1RD0LF_1LE1RF_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15129_11 : ~halts (TM_from_str "1RB0RG_0RC0RA_0RD0LC_0LE---_1LF1LE_0LG0RE_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15129_12 : ~halts (TM_from_str "1RB0RG_0RC0RA_0RD0LC_0LE1RA_1RD0LF_1LE1RF_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15129_13 : ~halts (TM_from_str "1RB0RG_0RC0RA_0RD0LD_0LE1RA_1RD0LF_1LE1RF_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15129_14 : ~halts (TM_from_str "1RB0RG_0RC0RA_0RD0LE_0LE---_1LF1LE_0LG0RE_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
