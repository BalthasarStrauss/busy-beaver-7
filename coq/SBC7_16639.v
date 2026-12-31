(* SBC7_16639.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16639) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16639_00 : ~halts (TM_from_str "1RB1RB_1LC0RD_1LD1RB_0LE0RG_1RF0LF_0RC0LF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16639_01 : ~halts (TM_from_str "1RB1RB_1LC0RD_1LD1RB_0LE0RG_1RF0LF_0RC1LD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16639_02 : ~halts (TM_from_str "1RB1RB_1LC0RD_1LD1RB_0LE0RG_1RF0LF_0RC1RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_16639_03 : ~halts (TM_from_str "1RB1RB_1LC0RD_1RD1LC_0LE1RA_1RF0LG_0RG---_1LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_16639_04 : ~halts (TM_from_str "1RB1RB_1LC0RD_1RF0LD_0LE0RG_1LF0LE_1RD0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LD_1LF0RD_0RE0LG_1RF0RE_1LD0RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_16639_05 : ~halts (TM_from_str "1RB1RB_1LC0RE_0LA1LD_0RB---_1LG1RF_0LG0RA_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LE_0RA1RD_0LB---_1RG1LF_0RG0LA_0RB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111011 d1=101011 d1a=1 *)
Lemma sbc7_16639_06 : ~halts (TM_from_str "1RB1RB_1LC0RE_1RA1LD_1LE0LE_1RF0LB_0LG1RG_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [1] [1;1;0] [1] [1;1;1;0;1;1] [1;0;1;0;1;1] [1;1;0;1;1;0] [1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111011 d1=101011 d1a=1 *)
Lemma sbc7_16639_07 : ~halts (TM_from_str "1RB1RB_1LC0RE_1RA1LD_1LE0LE_1RF0LB_1RA1RG_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [1] [1;1;0] [1] [1;1;1;0;1;1] [1;0;1;0;1;1] [1;1;0;1;1;0] [1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=1111 d1=1110 d1a=1 *)
Lemma sbc7_16639_08 : ~halts (TM_from_str "1RB1RB_1LC0RF_---0LD_0LE1LE_1LF0LB_1RG1RF_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [1] [1] [0] [1] [1;1;1;1] [1;1;1;0] [0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16639_09 : ~halts (TM_from_str "1RB1RB_1LC0RF_---1LD_1LE1RG_1RA0RC_0RE1RB_0LB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16639_10 : ~halts (TM_from_str "1RB1RB_1LC0RF_---1LD_1LE1RG_1RA0RC_1RE1RB_0LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16639_11 : ~halts (TM_from_str "1RB1RB_1LC0RF_---1LD_1LE1RG_1RA0RC_1RE1RB_0LF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16639_12 : ~halts (TM_from_str "1RB1RB_1LC0RF_---1LD_1LE1RG_1RA0RC_1RE1RB_1LC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16639_13 : ~halts (TM_from_str "1RB1RB_1LC0RF_0LE0LD_0LB0LD_1RE0RB_0RG1LE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16639_14 : ~halts (TM_from_str "1RB1RB_1LC0RF_0LE0LD_0RB0LG_1RA0RB_0RE1RB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
