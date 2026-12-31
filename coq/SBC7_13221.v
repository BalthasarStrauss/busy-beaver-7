(* SBC7_13221.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13221) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13221_00 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1RE_0LA0RF_0RD1RB_0RC---_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13221_01 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1RE_0LA0RF_0RD1RD_0RC---_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13221_02 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1RE_0LA1LB_0RF---_1RA1RA_0LC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13221_03 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1RE_0LA1LB_0RF---_1RA1RA_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13221_04 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1RE_0LA1LF_0RD0LA_0RF0RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13221_05 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1RE_0LA1LF_0RD0LB_0RF0RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13221_06 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1RE_0LA1LF_0RD1RD_0RF0RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13221_07 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1RF_0LE1RB_1LB0RB_1RD0LA_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13221_08 : ~halts (TM_from_str "1RB0LB_0RC0RG_1RD0RC_1LE1RB_0RA0LF_0LA1RE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13221_09 : ~halts (TM_from_str "1RB0LB_0RC1LB_1RD0LG_1RE0RG_1RF---_0LA0RG_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B G D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13221_10 : ~halts (TM_from_str "1RB0LB_0RC1LB_1RD1RE_1LE0RE_0RG0LF_0LA---_0LF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13221_11 : ~halts (TM_from_str "1RB0LB_0RC1LB_1RD1RG_1LE0RE_0RF0LE_0LG0RC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13221_12 : ~halts (TM_from_str "1RB0LB_0RC1LC_1LD1RE_0LA1RD_0RF0LA_1RA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_13221_13 : ~halts (TM_from_str "1RB0LB_0RC1LD_0RD1RC_0LE1LF_0LF---_1LG0RA_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RD_0LD1LC_0RE1RF_0RF---_1RG0LA_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13221_14 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LA1LE_0LA0RB_0RE1RF_0RD1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
