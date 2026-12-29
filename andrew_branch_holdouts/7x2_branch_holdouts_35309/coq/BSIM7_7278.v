(* BSIM7_7278.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7278) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14107394135 ops=264749681 p=12 *)
Lemma bsim_7278_00 : halts (TM_from_str "1RB1LD_1LC0LG_0LE1LD_1LB0RD_1RF0LA_1RD---_0RE0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 264749697). vm_cast_no_check (eq_refl (Some true)). Qed.
