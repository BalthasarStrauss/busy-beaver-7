(* SBC7_13426.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13426) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13426_00 : ~halts (TM_from_str "1RB0LC_0RC0RB_1LD1RF_0LE0RA_1RB1RC_1RG---_1RE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13426_01 : ~halts (TM_from_str "1RB0LC_0RC0RC_1LD1RE_0LE0RA_0RF1RC_1LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13426_02 : ~halts (TM_from_str "1RB0LC_0RC0RC_1RD1LF_1RE1RG_1LA0RA_1RA0LE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110110 d1a=- *)
Lemma sbc7_13426_03 : ~halts (TM_from_str "1RB0LC_0RC0RC_1RD1RF_1LE0LF_1LA0LD_0LG1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LC_1LD1LF_1RE0RF_1RA0RD_0RG1RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_13426_04 : ~halts (TM_from_str "1RB0LC_0RC0RD_0LD0RG_1LE1LG_0LG0LF_1RA---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LD_0RD0LG_1RE1RG_0RG0RF_1LA---_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat G C G [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13426_05 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LA0LC_1RE0LC_1RF0RG_1LA0RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13426_06 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LA0LC_1RE0LC_1RF0RG_1LC0RD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13426_07 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LA0LF_1RE1RD_1RF0RG_1LA1RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13426_08 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LA0LF_1RE1RE_1RF0RG_1LA1RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13426_09 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LA0RC_1RE0LF_1LA1RG_1LB---_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13426_10 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LA0RE_1RE0LF_1LA1RG_1LB---_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13426_11 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LA1LF_1RE1LB_1RC0RG_0RA1RB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_13426_12 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LD0RA_1LE0RG_1LA0LF_0LE---_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LD_1RD0LA_1RE0LG_1RA0RF_0RE---_1LB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D E [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_13426_13 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LD0RA_1LE0RG_1LA0LF_0LE---_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LD_1RD0LA_1RE0LG_1RA0RF_0RE---_1LD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_13426_14 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LD0RF_0LE0LC_1RF0LC_1RG---_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D A [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
