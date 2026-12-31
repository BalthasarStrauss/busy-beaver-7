(* SBC7_16640.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16640) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16640_00 : ~halts (TM_from_str "1RB1RB_1LC0RF_0LE0LD_1LC0LC_1RE0RB_1RG1LE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16640_01 : ~halts (TM_from_str "1RB1RB_1LC0RF_0LE0LD_1LC0LD_1RE0RB_1RG1LE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16640_02 : ~halts (TM_from_str "1RB1RB_1LC0RF_0LE0LD_1RC0LG_1RA0RB_0RE1RB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100100 d1=100101 d1a=101 *)
Lemma sbc7_16640_03 : ~halts (TM_from_str "1RB1RB_1LC0RF_0RG1LD_0LE---_1LF0LB_1RG0RA_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F B [0] [0] [1] [0] [1;0;0;1;0;0] [1;0;0;1;0;1] [1;1;1;1;1;1] [1;0;1] [1;0;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16640_04 : ~halts (TM_from_str "1RB1RB_1LC0RF_0RG1LD_0LE0LF_1LA0LC_1RC---_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_0LG1RD_0RE0RF_1RA0RC_1LC---_0RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16640_05 : ~halts (TM_from_str "1RB1RB_1LC0RF_0RG1LD_1LE0LE_1RA0RC_1RE1RB_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16640_06 : ~halts (TM_from_str "1RB1RB_1LC0RF_0RG1LD_1LE0RG_1RA0RC_0RE1RB_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100100 d1=100101 d1a=101 *)
Lemma sbc7_16640_07 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LA1LD_0LE---_1LF0LB_1RG0RA_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F B [0] [0] [1] [0] [1;0;0;1;0;0] [1;0;0;1;0;1] [1;1;1;1;1;1] [1;0;1] [1;0;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16640_08 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LD0LC_1LE0LG_0LF0LB_1RA1LD_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RD0RC_1RE0RG_0RF0RB_1LA1RD_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16640_09 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE0LD_0LC0LG_1LA0LA_0RA1LA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RE0RD_0RC0RG_1RA0RA_0LA1RA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16640_10 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE0LD_0LC0RG_1LF0LE_0RA0RD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RE0RD_0RC0LG_1RF0RE_0LA0LD_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16640_11 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE0LD_0LC0RG_1LF0LE_0RA0RD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RE0RD_0RC0LG_1RF0RE_0LA0LD_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_16640_12 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE1LD_0LC---_1LF0LA_0RA0RG_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RE1RD_0RC---_1RF0RA_0LA0LG_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_16640_13 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE1LD_0LC---_1LF0LA_0RA0RG_0RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RE1RD_0RC---_1RF0RA_0LA0LG_0LC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_16640_14 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE1LD_0LC0RA_1LF0LA_1LG1RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RE1RD_0RC0LA_1RF0RA_1RG1LC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.
