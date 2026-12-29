(* BSIM7_7251.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7251) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17397627096 ops=264749681 p=12 *)
Lemma bsim_7251_00 : halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RF0LE_1RF0LA_1RG---_1LB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 264749697). vm_cast_no_check (eq_refl (Some true)). Qed.
