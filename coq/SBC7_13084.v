(* SBC7_13084.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13084) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13084_00 : ~halts (TM_from_str "1RB---_1LC0RD_0RC0LD_0RE0LG_1LF1RA_1RF1RE_1LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G A D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_13084_01 : ~halts (TM_from_str "1RB---_1LC0RD_0RF0LD_1RE1LF_1RB0RA_0LG0LB_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_13084_02 : ~halts (TM_from_str "1RB---_1LC0RD_0RF1RB_0LE0LC_0RB0RA_0LG1RG_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_13084_03 : ~halts (TM_from_str "1RB---_1LC0RD_0RG0LD_1RE0LF_1RB0RA_1LC0RG_1LG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13084_04 : ~halts (TM_from_str "1RB---_1LC0RD_1RD0LC_0RE0RG_0LB1RF_0RB1RA_0LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13084_05 : ~halts (TM_from_str "1RB---_1LC0RD_1RD0LC_0RE1RB_1LG1RF_0RB1RA_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13084_06 : ~halts (TM_from_str "1RB---_1LC0RD_1RD0LC_0RE1RF_0LB1RF_0RG---_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_13084_07 : ~halts (TM_from_str "1RB---_1LC0RD_1RE0LD_1LC0LF_0RB1RA_0RG1LG_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_1LE0RD_1RC0RF_0LB1LA_0LG1RG_1RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F D [1] [0] [1] [0] [0;0;1;0] [0;1;1;0] [1;1;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13084_08 : ~halts (TM_from_str "1RB---_1LC0RD_1RE0RD_0RE1LE_0LF0RA_1LC0RG_1RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13084_09 : ~halts (TM_from_str "1RB---_1LC0RE_0LA1LD_0RB1LG_0LF1LA_0RD0LC_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0RA1RD_0LB1RG_0RF1RA_0LD0RC_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13084_10 : ~halts (TM_from_str "1RB---_1LC0RE_0LD0LD_1RA1LE_1LF0RG_1LC0LF_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0RD0RD_1LA1RE_1RF0LG_1RC0RF_0RD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G F E [0] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13084_11 : ~halts (TM_from_str "1RB---_1LC0RE_1LF1LD_0RE1RB_0RG0LC_1RG1LD_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13084_12 : ~halts (TM_from_str "1RB---_1LC0RE_1LF1RD_0RF1LE_0RG1LD_1RG0LC_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13084_13 : ~halts (TM_from_str "1RB---_1LC0RE_1LG1LD_0RE1RB_0RF0LE_0LC0RA_1RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13084_14 : ~halts (TM_from_str "1RB---_1LC0RE_1RD1LD_0RE0RF_0RG0LB_1RB1LF_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
