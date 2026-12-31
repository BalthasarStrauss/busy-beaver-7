(* SBC7_16680.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16680) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_16680_00 : ~halts (TM_from_str "1RB1RC_0LA1RG_1RD---_0LE0RA_0RG1RF_1LG0LD_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_16680_01 : ~halts (TM_from_str "1RB1RC_0LA1RG_1RD0LE_1LC0RA_0RF1LE_1RB0LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16680_02 : ~halts (TM_from_str "1RB1RC_0LA1RG_1RD0LE_1LC0RA_0RF1LE_1RE0LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_16680_03 : ~halts (TM_from_str "1RB1RC_0LA1RG_1RD0LF_0LE0RA_0RC1RF_1LC0LD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_16680_04 : ~halts (TM_from_str "1RB1RC_0LA1RG_1RD0LF_0LE0RA_0RC1RF_1LC0LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_16680_05 : ~halts (TM_from_str "1RB1RC_0LA1RG_1RD0LF_0LE0RA_0RG1RF_1LC0LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16680_06 : ~halts (TM_from_str "1RB1RC_0LA1RG_1RD0LG_1RE0LF_0LD1RA_1LD1RF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16680_07 : ~halts (TM_from_str "1RB1RC_0LB0RC_0LD1RG_1RE0LE_0RF1LC_1LC1RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16680_08 : ~halts (TM_from_str "1RB1RC_0LB1LC_1LD0LB_1RE0RB_1RG1RF_0RD0RE_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_16680_09 : ~halts (TM_from_str "1RB1RC_0LB1RC_1LD0RF_1LA0LE_1RF1LD_0RD0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_16680_10 : ~halts (TM_from_str "1RB1RC_0LB1RC_1RD---_0LE0RA_0RG1RF_1LG0LD_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_16680_11 : ~halts (TM_from_str "1RB1RC_0LB1RC_1RD---_1LE0RA_0RG0LF_0LG0LD_1RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_16680_12 : ~halts (TM_from_str "1RB1RC_0LB1RC_1RD0RB_0LE0RA_1LF1RE_1RB0LG_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_16680_13 : ~halts (TM_from_str "1RB1RC_0LC---_0LD1LC_1RE0LE_0RF0RD_0LA1RG_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC---_0RD1RC_1LE0RE_0LF0LD_0RA1LG_0RE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_16680_14 : ~halts (TM_from_str "1RB1RC_0LC---_0LD1LC_1RE0LE_0RF0RD_0LA1RG_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC---_0RD1RC_1LE0RE_0LF0LD_0RA1LG_1RG1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
