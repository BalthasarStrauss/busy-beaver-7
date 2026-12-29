(* BSIM7_1530.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1530) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=19352977443 ops=264749681 p=12 *)
Lemma bsim_1530_00 : ~ halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0LG0LE_1RF0LA_1RF1RA_---1RD") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 264749697). vm_cast_no_check (eq_refl (Some false)). Qed.
