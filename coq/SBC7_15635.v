(* SBC7_15635.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15635) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15635_00 : ~halts (TM_from_str "1RB1LC_1LC0RE_0LD0RC_1LA0RF_1RD---_0RG1LB_1LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_0RD0LC_1RA0LF_1LD---_0LG1RB_1RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15635_01 : ~halts (TM_from_str "1RB1LC_1LC0RE_0LD0RC_1LA0RF_1RD---_1RG0LC_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_0RD0LC_1RA0LF_1LD---_1LG0RC_0LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15635_02 : ~halts (TM_from_str "1RB1LC_1LC0RE_0LD0RC_1LA0RF_1RD---_1RG1LB_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_0RD0LC_1RA0LF_1LD---_1LG1RB_0LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15635_03 : ~halts (TM_from_str "1RB1LC_1LC0RE_0LD1LC_1LA0RC_0RF0RB_1RB1RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E D [1] [0] [0;1;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15635_04 : ~halts (TM_from_str "1RB1LC_1LC0RE_0LD1LC_1LA0RC_0RF0RB_1RD1RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E D [1] [0] [0;1;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_15635_05 : ~halts (TM_from_str "1RB1LC_1LC0RE_0LE0LD_0LE1LA_1RF0LB_0RG---_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_0RE0RD_0RE1RA_1LF0RB_0LG---_1LD1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_15635_06 : ~halts (TM_from_str "1RB1LC_1LC0RE_0LE0LD_1LB1LG_1RA1RF_0RD0LB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_0RE0RD_1RB1RG_1LA1LF_0LD0RB_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C F [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15635_07 : ~halts (TM_from_str "1RB1LC_1LC0RE_0LF0LD_1LA0LB_1RF---_1LA0RG_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_0RF0RD_1RA0RB_1LF---_1RA0LG_0LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_15635_08 : ~halts (TM_from_str "1RB1LC_1LC0RE_0LF1LD_0RB0RG_1RF1LC_1LA1RD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C D E [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15635_09 : ~halts (TM_from_str "1RB1LC_1LC0RE_0RD0LD_1RE0LA_0RF1LG_1LC1RD_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15635_10 : ~halts (TM_from_str "1RB1LC_1LC0RE_0RF0LD_1LA0LG_0LC0LA_1RB0LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_0LF0RD_1RA0RG_0RC0RA_1LB0RE_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15635_11 : ~halts (TM_from_str "1RB1LC_1LC0RE_0RF1RD_---0LE_1RG1RC_0RB0LG_1LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15635_12 : ~halts (TM_from_str "1RB1LC_1LC0RE_0RF1RD_---0LE_1RG1RC_0RB0LG_1LA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15635_13 : ~halts (TM_from_str "1RB1LC_1LC0RE_0RG0RD_---1LE_1RF---_1LA0RG_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15635_14 : ~halts (TM_from_str "1RB1LC_1LC0RE_0RG0RD_---1LE_1RF1RC_1LA0LE_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
