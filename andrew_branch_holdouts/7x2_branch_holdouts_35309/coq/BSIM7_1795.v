(* BSIM7_1795.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1795) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10365683480 ops=5821487 p=6 *)
Lemma bsim_1795_00 : halts (TM_from_str "1RB0RE_1LC1LF_1RA1LD_0LB0RD_1RD---_1LG1LB_0LA0LG") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 5821503). vm_cast_no_check (eq_refl (Some true)). Qed.
