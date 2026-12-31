(* SBC7_17183.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17183) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_17183_00 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LA0LD_1LE---_1LF1LE_0LB0LG_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RA0RD_1RE---_1RF1RE_0RB0RG_1RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_17183_01 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LA0LD_1LE---_1LF1LE_0LB1LG_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RA0RD_1RE---_1RF1RE_0RB1RG_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_17183_02 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LA0LD_1LE---_1LF1LE_0LB1LG_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RA0RD_1RE---_1RF1RE_0RB1RG_1LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F E [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_17183_03 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LA0LD_1LE---_1LF1LE_1RF1LG_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RA0RD_1RE---_1RF1RE_1LF1RG_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17183_04 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LA1LD_0RE---_1LF1LE_0LB1LG_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RA1RD_0LE---_1RF1RE_0RB1RG_1LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17183_05 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LA1LD_0RE---_1LF1LE_0LB1LG_1RG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RA1RD_0LE---_1RF1RE_0RB1RG_1LG0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17183_06 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LA1LD_1LE---_1RB0LB_0LB1LG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RA1RD_1RE---_1LB0RB_0RB1RG_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17183_07 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LA1LD_1LE1RG_1RB0LB_0LB0LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RA1RD_1RE1LG_1LB0RB_0RB0RD_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_17183_08 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LB_1LE0RG_0RA1LB_1LC1RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A B [1] [0] [1] [0] [0;1;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_17183_09 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LB_1LE0RG_1RE1LB_1LC1RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A B [1] [0] [1] [0] [0;1;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=110 d1a=- *)
Lemma sbc7_17183_10 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LB_1LE1LG_0RB---_0LC0RB_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [1] [0] [1] [0] [1;0;0] [1;1;0] [1;1;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_17183_11 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LE0LD_0RB---_1RB0LB_1RG0LC_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RE0RD_0LB---_1LB0RB_1LG0RC_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_17183_12 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LE0LD_0RB---_1RB0LB_1RG0LC_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RE0RD_0LB---_1LB0RB_1LG0RC_0RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17183_13 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LE0RD_0RG1LE_1LA---_0RC0LF_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17183_14 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LE0RD_0RG1RE_1LA---_0RC0LF_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A C G [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.
