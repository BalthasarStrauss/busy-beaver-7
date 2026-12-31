(* BSIM7_17848.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17848) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46689130356 ops=24935378 p=12 *)
Lemma bsim_17848_00 : halts (TM_from_str "1RB1RC_1RC0LD_1LD1LE_0RC0LA_1LG0RF_1RE1RF_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24935394). vm_cast_no_check (eq_refl (Some true)). Qed.
