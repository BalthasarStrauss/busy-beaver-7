(* SBC7_13065.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13065) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_13065_00 : ~halts (TM_from_str "1RB---_0LC0RE_1LD1RC_0RC0LE_1RF0LC_1RG1RA_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E A [0] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_13065_01 : ~halts (TM_from_str "1RB---_0LC0RE_1LD1RC_0RD0LE_1RF0LC_0RG1RA_1LE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B F [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13065_02 : ~halts (TM_from_str "1RB---_0LC0RE_1LD1RC_1RG0LE_0RF0LC_0LD1RA_0LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13065_03 : ~halts (TM_from_str "1RB---_0LC0RE_1RF1RD_1LB1RG_0RF0LD_0RD0LB_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13065_04 : ~halts (TM_from_str "1RB---_0LC0RF_0RA0RD_1LE0RC_0LF0LD_1RE0LG_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_13065_05 : ~halts (TM_from_str "1RB---_0LC0RF_0RA1RD_1LE0LB_1RB0LD_1RG1RA_0LG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_13065_06 : ~halts (TM_from_str "1RB---_0LC0RF_0RA1RD_1LE0LB_1RB0LD_1RG1RA_0LG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13065_07 : ~halts (TM_from_str "1RB---_0LC0RF_0RE0LD_1LE1LB_1LA1LB_0LD1RG_0RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_0LE0RD_1RE1RB_1RA1RB_0RD1LG_0LC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D B [0] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_13065_08 : ~halts (TM_from_str "1RB---_0LC0RF_0RE1RD_1LE0LB_1RB0LD_1RG1RA_0LG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_13065_09 : ~halts (TM_from_str "1RB---_0LC0RF_0RE1RD_1LE0LB_1RB0LD_1RG1RE_0LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13065_10 : ~halts (TM_from_str "1RB---_0LC0RF_0RF0LD_0LE1LA_1RF1LB_1LG0RG_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_0LF0RD_0RE1RA_1LF1RB_1RG0LG_0RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13065_11 : ~halts (TM_from_str "1RB---_0LC0RF_0RF1RD_0LE---_0RG0LC_1LD1RE_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13065_12 : ~halts (TM_from_str "1RB---_0LC0RF_0RF1RD_1LE0RE_1RG1LC_0RG0LB_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13065_13 : ~halts (TM_from_str "1RB---_0LC0RF_1LA0RD_0LE1LC_0RC1LF_1LG0RC_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_1RA0LD_0RE1RC_0LC1RF_1RG0LC_0RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13065_14 : ~halts (TM_from_str "1RB---_0LC0RF_1LD0LC_0RE0LG_1LB1LA_1RD0RG_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_1RD0RC_0LE0RG_1RB1RA_1LD0LG_1LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C G [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
