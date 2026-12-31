(* SBC7_14006.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14006) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14006_00 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1LF_1LA1RB_1LC1RB_0LA0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD1RF_1RA1LB_1RC1LB_0RA0RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_14006_01 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1LF_1LA1RB_1LC1RB_0LA0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD1RF_1RA1LB_1RC1LB_0RA0RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F E [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_14006_02 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1RB_0LE1RA_1RC0LF_1LC0LB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C B [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_14006_03 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1RB_1LD1RA_1RC0LF_1LC0LB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C B [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_14006_04 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1RE_0LA---_0RF0LG_1LD1RA_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_14006_05 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1RE_0LC0RB_0RF0LD_1LG1RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14006_06 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1RE_0RE0RA_0RF0LE_1LG0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A F C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14006_07 : ~halts (TM_from_str "1RB0LE_1LB0LC_1RD0LA_0LD1RE_0RF1RG_0LA1RC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_14006_08 : ~halts (TM_from_str "1RB0LE_1LB0LC_1RD0LA_0LD1RE_0RF1RG_1LG1RC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14006_09 : ~halts (TM_from_str "1RB0LE_1LB0LC_1RD0LA_0LE0RE_0RG1RF_0RG---_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14006_10 : ~halts (TM_from_str "1RB0LE_1LB0LC_1RD0LA_0LE0RF_0RG1RF_0RG---_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14006_11 : ~halts (TM_from_str "1RB0LE_1LB0LC_1RD0LA_0LE0RG_0RF1RE_0LA1RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14006_12 : ~halts (TM_from_str "1RB0LE_1LB0LC_1RD0RG_0LE0RE_0RF1RE_0LA1RC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14006_13 : ~halts (TM_from_str "1RB0LE_1LB0LC_1RD1LF_0RE1LE_0LA0RF_1LE0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0RC_1LD1RF_0LE1RE_0RA0LF_1RE0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E F [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14006_14 : ~halts (TM_from_str "1RB0LE_1LB0LC_1RD1LG_1LE1LF_0LC1RF_---0RG_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0RC_1LD1RG_1RE1RF_0RC1LF_---0LG_0RA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
