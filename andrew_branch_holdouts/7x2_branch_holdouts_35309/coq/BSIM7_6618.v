(* BSIM7_6618.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6618) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12282519520 ops=143045835 p=12 *)
Lemma bsim_6618_00 : halts (TM_from_str "1RB1RF_1RC---_1RD0LD_1RE0LF_0LA0RE_1RG1LD_1LF1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 143045851). vm_cast_no_check (eq_refl (Some true)). Qed.
